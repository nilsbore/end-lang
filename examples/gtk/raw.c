#include "raw.end.h"
#include <gtk/gtk.h>

bool raw_initialize(void) { return gtk_init_check(); }

void raw_loop(void) {
    while (g_list_model_get_n_items(gtk_window_get_toplevels()) > 0) g_main_context_iteration(NULL, true);
}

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
}
void raw_show(raw_Widget *window) { gtk_window_present(GTK_WINDOW(end_pointer(window))); }
void raw_destroy(raw_Widget *window) { close_window(GTK_WINDOW(end_pointer(window))); }
void raw_askToClose(raw_Widget *window) { gtk_window_close(GTK_WINDOW(end_pointer(window))); }

raw_Widget *raw_box(bool is_row, int32_t spacing) {
    GtkWidget *box = gtk_box_new(is_row ? GTK_ORIENTATION_HORIZONTAL : GTK_ORIENTATION_VERTICAL, spacing);
    gtk_widget_set_margin_start(box, spacing);
    gtk_widget_set_margin_end(box, spacing);
    gtk_widget_set_margin_top(box, spacing);
    gtk_widget_set_margin_bottom(box, spacing);
    return own(box);
}
void raw_append(raw_Widget *box, raw_Widget *child) { gtk_box_append(GTK_BOX(end_pointer(box)), end_pointer(child)); }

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
void raw_setEntry(raw_Widget *entry, const end_text *text) { gtk_editable_set_text(GTK_EDITABLE(end_pointer(entry)), end_c_text(text)); }
static void changed(GtkEditable *entry, void *f) { raw_onChange_f(f, end_make_text(gtk_editable_get_text(entry), -1)); }
void raw_onChange(raw_Widget *entry, struct raw_onChange_f *f) {
    end_keep(&f->kept);
    connect(entry, "changed", G_CALLBACK(changed), f);
}
