#include "raw.end.h"
#include <gtk/gtk.h>

bool raw_initialize(void) { return gtk_init_check(); }

static bool has_windows(void) { return g_list_model_get_n_items(gtk_window_get_toplevels()) > 0; }

bool raw_handleEvents(void) {
    if (has_windows()) g_main_context_iteration(NULL, true);
    return has_windows();
}

void raw_wakeUp(void) { g_main_context_wakeup(NULL); }

static gboolean run_later(void *f) {
    raw_later_f(f);
    return G_SOURCE_REMOVE;
}

// GTK calls `end_drop` itself when it needs a function no more.
void raw_later(struct raw_later_f *f) {
    end_keep(&f->kept);
    g_idle_add_full(G_PRIORITY_DEFAULT, run_later, f, end_drop);
}

static raw_Widget *own(void *widget) { return end_make_handle_here(g_object_ref_sink(widget), g_object_unref); }

static void drop_function(void *f, GClosure *closure) { end_drop(f); }

static void connect(raw_Widget *widget, const char *signal, GCallback call, void *f) {
    g_signal_connect_data(end_pointer(widget), signal, call, f, drop_function, 0);
}

// Also takes it apart. A function for a button can use the window, which has the button, so they would keep each other forever. Removing the
// content is not enough, since a window remembers which widget had the focus.
static void close_window(GtkWindow *window) {
    g_object_ref(window);
    gtk_window_destroy(window);
    g_object_run_dispose(G_OBJECT(window));
    g_object_unref(window);
}

// When somebody closes it, and not the program
static gboolean closing(GtkWindow *window, void *nothing) {
    close_window(window);
    return true;
}

raw_Widget *raw_window(const end_text *title, int32_t width, int32_t height) {
    GtkWidget *window = gtk_window_new();
    gtk_window_set_title(GTK_WINDOW(window), end_c_text(title));
    gtk_window_set_default_size(GTK_WINDOW(window), width, height);
    g_signal_connect(window, "close-request", G_CALLBACK(closing), NULL);
    return own(window);
}
void raw_setContent(raw_Widget *window, raw_Widget *content) {
    gtk_window_set_child(GTK_WINDOW(end_pointer(window)), end_pointer(content));
    gtk_widget_set_margin_start(end_pointer(content), 12);
    gtk_widget_set_margin_end(end_pointer(content), 12);
    gtk_widget_set_margin_top(end_pointer(content), 12);
    gtk_widget_set_margin_bottom(end_pointer(content), 12);
}
void raw_show(raw_Widget *window) { gtk_window_present(GTK_WINDOW(end_pointer(window))); }
void raw_destroy(raw_Widget *window) { close_window(GTK_WINDOW(end_pointer(window))); }
void raw_askToClose(raw_Widget *window) { gtk_window_close(GTK_WINDOW(end_pointer(window))); }

raw_Widget *raw_box(bool is_row, int32_t spacing) {
    return own(gtk_box_new(is_row ? GTK_ORIENTATION_HORIZONTAL : GTK_ORIENTATION_VERTICAL, spacing));
}

// In a row, all children are at the same height.
static void center(GtkWidget *box, GtkWidget *child) {
    if (gtk_orientable_get_orientation(GTK_ORIENTABLE(box)) == GTK_ORIENTATION_HORIZONTAL) gtk_widget_set_valign(child, GTK_ALIGN_CENTER);
}
void raw_append(raw_Widget *box, raw_Widget *child) {
    gtk_box_append(GTK_BOX(end_pointer(box)), end_pointer(child));
    center(end_pointer(box), end_pointer(child));
}

void raw_place(raw_Widget *box, raw_Widget *child, raw_Widget *before) {
    GtkWidget *in = end_pointer(box), *widget = end_pointer(child), *after = before ? end_pointer(before) : NULL;
    if (gtk_widget_get_parent(widget) != in) {
        gtk_box_insert_child_after(GTK_BOX(in), widget, after);
        center(in, widget);
    }
    if (gtk_widget_get_prev_sibling(widget) != after) gtk_box_reorder_child_after(GTK_BOX(in), widget, after);
}
void raw_remove(raw_Widget *child) {
    GtkWidget *parent = gtk_widget_get_parent(end_pointer(child));
    if (GTK_IS_BOX(parent)) gtk_box_remove(GTK_BOX(parent), end_pointer(child));
}
void raw_setVisible(raw_Widget *widget, bool on) { gtk_widget_set_visible(end_pointer(widget), on); }

raw_Widget *raw_scrolled(raw_Widget *content) {
    GtkWidget *scrolled = gtk_scrolled_window_new();
    gtk_scrolled_window_set_child(GTK_SCROLLED_WINDOW(scrolled), end_pointer(content));
    return own(scrolled);
}

raw_Widget *raw_label(const end_text *text) { return own(gtk_label_new(end_c_text(text))); }
void raw_setLabel(raw_Widget *label, const end_text *text) { gtk_label_set_text(GTK_LABEL(end_pointer(label)), end_c_text(text)); }
end_new_text *raw_labelText(raw_Widget *label) { return end_make_text(gtk_label_get_text(GTK_LABEL(end_pointer(label))), -1); }

raw_Widget *raw_button(const end_text *text) { return own(gtk_button_new_with_label(end_c_text(text))); }
static void clicked(GtkButton *button, void *f) { raw_onClick_f(f); }
void raw_onClick(raw_Widget *button, struct raw_onClick_f *f) {
    end_keep(&f->kept);
    connect(button, "clicked", G_CALLBACK(clicked), f);
}
void raw_click(raw_Widget *button) { g_signal_emit_by_name(end_pointer(button), "clicked"); }

raw_Widget *raw_entry(const end_text *text) {
    GtkWidget *entry = gtk_entry_new();
    gtk_editable_set_text(GTK_EDITABLE(entry), end_c_text(text));
    return own(entry);
}
end_new_text *raw_entryText(raw_Widget *entry) { return end_make_text(gtk_editable_get_text(GTK_EDITABLE(end_pointer(entry))), -1); }
static void changed(GtkEditable *entry, void *f) { raw_onChange_f(f, end_make_text(gtk_editable_get_text(entry), -1)); }
void raw_setEntry(raw_Widget *entry, const end_text *text) {
    GtkEditable *editable = GTK_EDITABLE(end_pointer(entry));
    // Setting the same text would move the cursor to the start.
    if (!strcmp(gtk_editable_get_text(editable), end_c_text(text))) return;
    g_signal_handlers_block_matched(editable, G_SIGNAL_MATCH_FUNC, 0, 0, NULL, changed, NULL);
    gtk_editable_set_text(editable, end_c_text(text));
    gtk_editable_set_position(editable, -1);
    g_signal_handlers_unblock_matched(editable, G_SIGNAL_MATCH_FUNC, 0, 0, NULL, changed, NULL);
}
void raw_setHint(raw_Widget *entry, const end_text *text) { gtk_entry_set_placeholder_text(GTK_ENTRY(end_pointer(entry)), end_c_text(text)); }
// Like somebody who goes on writing, if the text starts with the old one. Otherwise, GTK tells of two changes: no text, and the new one.
static void write_text(GtkEditable *entry, const char *text) {
    size_t length = strlen(gtk_editable_get_text(entry));
    if (strncmp(text, gtk_editable_get_text(entry), length)) gtk_editable_set_text(entry, text);
    else if (text[length]) {
        int end = -1;
        gtk_editable_set_position(entry, end);
        end = gtk_editable_get_position(entry);
        gtk_editable_insert_text(entry, text + length, -1, &end);
    }
}
void raw_enter(raw_Widget *entry, const end_text *text) { write_text(GTK_EDITABLE(end_pointer(entry)), end_c_text(text)); }
void raw_onChange(raw_Widget *entry, struct raw_onChange_f *f) {
    end_keep(&f->kept);
    connect(entry, "changed", G_CALLBACK(changed), f);
}

raw_Widget *raw_check(const end_text *text, bool on) {
    GtkWidget *check = gtk_check_button_new_with_label(end_c_text(text));
    gtk_check_button_set_active(GTK_CHECK_BUTTON(check), on);
    return own(check);
}
bool raw_isOn(raw_Widget *check) { return gtk_check_button_get_active(GTK_CHECK_BUTTON(end_pointer(check))); }
static void toggled(GtkCheckButton *check, void *f) { raw_onToggle_f(f, gtk_check_button_get_active(check)); }
void raw_setOn(raw_Widget *check, bool on) {
    void *button = end_pointer(check);
    g_signal_handlers_block_matched(button, G_SIGNAL_MATCH_FUNC, 0, 0, NULL, toggled, NULL);
    gtk_check_button_set_active(GTK_CHECK_BUTTON(button), on);
    g_signal_handlers_unblock_matched(button, G_SIGNAL_MATCH_FUNC, 0, 0, NULL, toggled, NULL);
}
void raw_onToggle(raw_Widget *check, struct raw_onToggle_f *f) {
    end_keep(&f->kept);
    connect(check, "toggled", G_CALLBACK(toggled), f);
}
void raw_toggle(raw_Widget *check) { gtk_check_button_set_active(GTK_CHECK_BUTTON(end_pointer(check)), !raw_isOn(check)); }

// A line for everything that is visible in it
static void write_outline(GtkWidget *widget, GString *text) {
    if (!gtk_widget_get_visible(widget)) return;
    if (GTK_IS_LABEL(widget)) g_string_append_printf(text, "%s\n", gtk_label_get_text(GTK_LABEL(widget)));
    else if (GTK_IS_BUTTON(widget)) g_string_append_printf(text, "(%s)\n", gtk_button_get_label(GTK_BUTTON(widget)));
    else if (GTK_IS_ENTRY(widget)) {
        const char *hint = gtk_entry_get_placeholder_text(GTK_ENTRY(widget));
        g_string_append_printf(text, "%s: %s_\n", hint ? hint : "", gtk_editable_get_text(GTK_EDITABLE(widget)));
    } else if (GTK_IS_CHECK_BUTTON(widget)) {
        GtkCheckButton *check = GTK_CHECK_BUTTON(widget);
        g_string_append_printf(text, "[%s] %s\n", gtk_check_button_get_active(check) ? "x" : " ", gtk_check_button_get_label(check));
    } else {
        for (GtkWidget *child = gtk_widget_get_first_child(widget); child; child = gtk_widget_get_next_sibling(child)) {
            write_outline(child, text);
        }
    }
}
end_new_text *raw_outline(raw_Widget *widget) {
    GString *text = g_string_new(NULL);
    write_outline(end_pointer(widget), text);
    end_new_text *result = end_make_text(text->str, text->len);
    g_string_free(text, true);
    return result;
}

static GtkWidget *find_line(GtkWidget *widget, int32_t *line) {
    if (!gtk_widget_get_visible(widget)) return NULL;
    if (GTK_IS_LABEL(widget) || GTK_IS_BUTTON(widget) || GTK_IS_ENTRY(widget) || GTK_IS_CHECK_BUTTON(widget)) {
        return (*line)-- == 0 ? widget : NULL;
    }
    for (GtkWidget *child = gtk_widget_get_first_child(widget); child; child = gtk_widget_get_next_sibling(child)) {
        GtkWidget *found = find_line(child, line);
        if (found) return found;
    }
    return NULL;
}
bool raw_use(raw_Widget *widget, int32_t line, const end_text *text) {
    GtkWidget *found = find_line(end_pointer(widget), &line);
    if (GTK_IS_BUTTON(found)) g_signal_emit_by_name(found, "clicked");
    else if (GTK_IS_ENTRY(found)) write_text(GTK_EDITABLE(found), end_c_text(text));
    else if (GTK_IS_CHECK_BUTTON(found)) gtk_check_button_set_active(GTK_CHECK_BUTTON(found), !gtk_check_button_get_active(GTK_CHECK_BUTTON(found)));
    else return false;
    return true;
}
