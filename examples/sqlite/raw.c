#include "raw.end.h"
#include "sqlite3.h"
#include <string.h>

static void close_connection(void *database) { sqlite3_close_v2(database); }
static void finalize(void *statement) { sqlite3_finalize(statement); }

void raw_connect(const end_text *path, raw_connect_result *result) {
    sqlite3 *database = NULL;
    result->code = sqlite3_open_v2(end_c_text(path), &database, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE, NULL);
    result->message = end_make_text_lossy(sqlite3_errmsg(database), -1);
    if (result->code == SQLITE_OK) {
        sqlite3_extended_result_codes(database, 1);
        result->connection = end_make_handle(database, close_connection);
    } else {
        // There can be one also if it could not be opened.
        sqlite3_close_v2(database);
    }
}

void raw_script(raw_Connection *database, const end_text *sql, raw_script_result *result) {
    char *message = NULL;
    result->code = sqlite3_exec(end_pointer(database), end_c_text(sql), NULL, NULL, &message);
    result->message = end_make_text_lossy(message ? message : "", -1);
    sqlite3_free(message);
}

void raw_prepare(raw_Connection *database, const end_text *sql, raw_prepare_result *result) {
    sqlite3_stmt *statement = NULL;
    const char *rest = "", *start = end_c_text(sql);
    // With the zero at the end, it does not have to copy the text.
    result->code = sqlite3_prepare_v2(end_pointer(database), start, (int)sql->length + 1, &statement, &rest);
    result->message = end_make_text_lossy(sqlite3_errmsg(end_pointer(database)), -1);
    result->rest = end_make_text_lossy(rest, -1);
    result->statement = end_make_handle_in(database, statement, finalize);
}

int64_t raw_changes(raw_Connection *database) { return sqlite3_changes64(end_pointer(database)); }
int64_t raw_lastRow(raw_Connection *database) { return sqlite3_last_insert_rowid(end_pointer(database)); }

int32_t raw_parameters(raw_Statement *statement) { return sqlite3_bind_parameter_count(end_pointer(statement)); }
int32_t raw_bindNull(raw_Statement *statement, int32_t at) { return sqlite3_bind_null(end_pointer(statement), at); }
int32_t raw_bindInteger(raw_Statement *statement, int32_t at, int64_t value) {
    return sqlite3_bind_int64(end_pointer(statement), at, value);
}
int32_t raw_bindReal(raw_Statement *statement, int32_t at, double value) {
    return sqlite3_bind_double(end_pointer(statement), at, value);
}
// SQLite makes a copy of these, since they are gone after the call.
int32_t raw_bindText(raw_Statement *statement, int32_t at, const end_text *value) {
    return sqlite3_bind_text64(end_pointer(statement), at, value->bytes, value->length, SQLITE_TRANSIENT, SQLITE_UTF8);
}
int32_t raw_bindBytes(raw_Statement *statement, int32_t at, const end_u8s *value) {
    return sqlite3_bind_blob64(end_pointer(statement), at, value->items, value->count, SQLITE_TRANSIENT);
}

void raw_step(raw_Statement *statement, raw_step_result *result) {
    result->code = sqlite3_step(end_pointer(statement));
    bool is_fine = result->code == SQLITE_ROW || result->code == SQLITE_DONE;
    result->message = end_make_text_lossy(is_fine ? "" : sqlite3_errmsg(sqlite3_db_handle(end_pointer(statement))), -1);
}

int32_t raw_columns(raw_Statement *statement) { return sqlite3_column_count(end_pointer(statement)); }
end_new_text *raw_columnName(raw_Statement *statement, int32_t at) {
    return end_make_text_lossy(sqlite3_column_name(end_pointer(statement), at), -1);
}
int32_t raw_columnKind(raw_Statement *statement, int32_t at) { return sqlite3_column_type(end_pointer(statement), at); }
int64_t raw_integerAt(raw_Statement *statement, int32_t at) { return sqlite3_column_int64(end_pointer(statement), at); }
double raw_realAt(raw_Statement *statement, int32_t at) { return sqlite3_column_double(end_pointer(statement), at); }
end_new_u8s *raw_bytesAt(raw_Statement *statement, int32_t at) {
    // In this order, as the first can change the size.
    const void *bytes = sqlite3_column_blob(end_pointer(statement), at);
    return end_make_u8s(bytes, bytes ? sqlite3_column_bytes(end_pointer(statement), at) : 0);
}
