#pragma once

#include <stdint.h>
#include <stdbool.h>

typedef enum {
    TK_IDENT,       // Identifiers
    TK_PUNCT,       // Punctuators & operators (+, ->, <<=, etc.)
    TK_KEYWORD,     // Reserved C keywords (int, while, struct, etc.)
    TK_STR,         // String literals ("...")
    TK_NUM,         // Numeric constants (integers and floats)
    TK_PP_NUM,      // Intermediate preprocessing number
    TK_EOF,         // End of file
} TokenKind;

typedef enum {
    NUM_INT,
    NUM_UINT,
    NUM_LONG,
    NUM_ULONG,
    NUM_LLONG,
    NUM_ULLONG,
    NUM_FLOAT,
    NUM_DOUBLE,
    NUM_LDOUBLE,
} NumKind;

typedef enum {
    STR_NONE,       // "..." or '...'
    STR_UTF8,       // u8"..."
    STR_UTF16,      // u"..." or u'...'
    STR_UTF32,      // U"..." or U'...'
    STR_WIDE,       // L"..." or L'...'
} StrPrefix;

typedef struct Token Token;
struct Token {
    TokenKind kind;
    Token *next;

    // Source location (tracked from .i line directives)
    const char *filename;
    int line_no;
    int col_no;
    bool at_bol;        // True if token is at beginning of line
    bool has_space;     // True if whitespace preceded this token

    // Raw text slice
    const char *loc;
    int len;

    // Numeric value (TK_NUM)
    NumKind num_kind;
    uint64_t ival;
    long double fval;

    // String / Char literal value (TK_STR)
    StrPrefix str_prefix;
    char *str;          // Null-terminated decoded byte buffer
    int str_len;        // Byte length including null terminator
};

typedef struct {
    const char *buf;
    const char *p;
    const char *line_start;
    const char *current_file;
    int current_line;
} Lexer;

Token *lex_string(const char *filename, const char *input);
void dump_lexer(Token* tok);