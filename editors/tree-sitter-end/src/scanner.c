// Lines and indentation, as in `src/lexer.rs`.
//
// The grammar decides where a line can end, by which tokens are valid. So inside brackets, and after an operator
// or comma, nothing is made here, and the line goes on. The scanner adds what the lexer of the compiler knows from
// the text: a line that starts with an operator or `.` continues the one before if it is indented more, one that
// starts with `else`, `elif` or `|` belongs to what is above it, and a block after `=>` inside brackets ends at
// the `,` or bracket after it.

#include "tree_sitter/parser.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum TokenType {
    NEWLINE,
    INDENT,
    DEDENT,
    // Never valid in the grammar. So all tokens are only valid at once while the parser recovers from an error.
    ERROR_SENTINEL,
};

#define MAX_DEPTH 256

typedef struct {
    uint32_t depth;
    uint16_t indents[MAX_DEPTH];
} Scanner;

static void advance(TSLexer *lexer) { lexer->advance(lexer, false); }
static void skip(TSLexer *lexer) { lexer->advance(lexer, true); }

static uint16_t current(Scanner *scanner) { return scanner->depth == 0 ? 0 : scanner->indents[scanner->depth - 1]; }

static bool is_word(int32_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c > 127;
}

static bool is_closer(int32_t c) { return c == ')' || c == ']' || c == '}' || c == ','; }

// What the next line starts with. Reads past it, which is fine, since the token has already ended.
typedef enum { OTHER, CONTINUES, BELONGS_ABOVE, CLOSER } Start;

static Start line_start(TSLexer *lexer) {
    int32_t c = lexer->lookahead;
    if (is_closer(c)) return CLOSER;
    switch (c) {
        case '+': case '-': case '*': case '/': case '%': case '<': case '>': case '.':
            return CONTINUES;
        case '=': case '!':
            advance(lexer);
            return lexer->lookahead == '=' ? CONTINUES : OTHER;
        case '&':
            advance(lexer);
            return lexer->lookahead == '&' ? CONTINUES : OTHER;
        case '|':
            advance(lexer);
            return lexer->lookahead == '|' ? CONTINUES : BELONGS_ABOVE;
        case 'e': {
            char word[5] = {0};
            int length = 0;
            while (is_word(lexer->lookahead) && length < 5) {
                word[length++] = (char)lexer->lookahead;
                advance(lexer);
            }
            bool whole = length == 4 && !is_word(lexer->lookahead);
            return whole && (strncmp(word, "else", 4) == 0 || strncmp(word, "elif", 4) == 0) ? BELONGS_ABOVE : OTHER;
        }
        default:
            return OTHER;
    }
}

bool tree_sitter_end_external_scanner_scan(void *payload, TSLexer *lexer, const bool *valid_symbols) {
    Scanner *scanner = payload;
    bool recovering = valid_symbols[ERROR_SENTINEL];

    // Every token here is empty, and what follows it is read again.
    lexer->mark_end(lexer);

    bool found_end_of_line = false;
    uint32_t indent = 0;
    int32_t first_comment_indent = -1;
    for (;;) {
        int32_t c = lexer->lookahead;
        if (c == '\n') {
            found_end_of_line = true;
            indent = 0;
            skip(lexer);
        } else if (c == ' ' || c == '\t') {
            indent++;
            skip(lexer);
        } else if (c == '\r' || c == '\f') {
            skip(lexer);
        } else if (c == '#') {
            // A comment after code on the same line is left to the grammar.
            if (!found_end_of_line) return false;
            // A comment line that is indented like the block before it belongs to that block.
            if (first_comment_indent == -1) first_comment_indent = (int32_t)indent;
            while (lexer->lookahead && lexer->lookahead != '\n') skip(lexer);
        } else if (lexer->eof(lexer)) {
            found_end_of_line = true;
            indent = 0;
            break;
        } else {
            break;
        }
    }

    // A block after `=>` inside brackets ends at the `,` or bracket after it, also on the same line.
    if (!found_end_of_line) {
        if (is_closer(lexer->lookahead) && valid_symbols[DEDENT] && !recovering && scanner->depth > 1) {
            scanner->depth--;
            lexer->result_symbol = DEDENT;
            return true;
        }
        return false;
    }

    uint16_t now = current(scanner);
    if (indent > now && valid_symbols[INDENT] && first_comment_indent < (int32_t)indent && scanner->depth < MAX_DEPTH) {
        scanner->indents[scanner->depth++] = (uint16_t)indent;
        lexer->result_symbol = INDENT;
        return true;
    }
    if (indent < now && valid_symbols[DEDENT] && first_comment_indent < (int32_t)now) {
        scanner->depth--;
        lexer->result_symbol = DEDENT;
        return true;
    }
    if (recovering) return false;
    bool must_start_block = valid_symbols[INDENT] && !valid_symbols[NEWLINE];
    if (!valid_symbols[NEWLINE] && !valid_symbols[DEDENT] && !must_start_block) return false;

    bool at_end = lexer->eof(lexer);
    Start start = at_end ? OTHER : line_start(lexer);
    // A line ends in `=`, `:` or `=>`, but the next one is not indented more. That only happens while the body
    // is being written. An empty block keeps what it belongs to whole, so that `indents.scm` can find that.
    if (must_start_block && indent <= now && start != BELONGS_ABOVE && start != CLOSER && scanner->depth < MAX_DEPTH) {
        scanner->indents[scanner->depth++] = now + 1;
        lexer->result_symbol = INDENT;
        return true;
    }
    if (start == CLOSER && valid_symbols[DEDENT] && scanner->depth > 1) {
        scanner->depth--;
        lexer->result_symbol = DEDENT;
        return true;
    }
    if (start == BELONGS_ABOVE && indent == now) return false;
    if (start == CONTINUES && indent > now) return false;
    if (valid_symbols[NEWLINE]) {
        lexer->result_symbol = NEWLINE;
        return true;
    }
    return false;
}

void *tree_sitter_end_external_scanner_create(void) {
    Scanner *scanner = calloc(1, sizeof(Scanner));
    scanner->indents[0] = 0;
    scanner->depth = 1;
    return scanner;
}

void tree_sitter_end_external_scanner_destroy(void *payload) { free(payload); }

unsigned tree_sitter_end_external_scanner_serialize(void *payload, char *buffer) {
    Scanner *scanner = payload;
    uint32_t depth = scanner->depth;
    if (depth * sizeof(uint16_t) > TREE_SITTER_SERIALIZATION_BUFFER_SIZE) {
        depth = TREE_SITTER_SERIALIZATION_BUFFER_SIZE / sizeof(uint16_t);
    }
    memcpy(buffer, scanner->indents, depth * sizeof(uint16_t));
    return depth * sizeof(uint16_t);
}

void tree_sitter_end_external_scanner_deserialize(void *payload, const char *buffer, unsigned length) {
    Scanner *scanner = payload;
    if (length == 0) {
        scanner->indents[0] = 0;
        scanner->depth = 1;
        return;
    }
    scanner->depth = length / sizeof(uint16_t);
    memcpy(scanner->indents, buffer, scanner->depth * sizeof(uint16_t));
}
