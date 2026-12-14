#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>
#include <string.h>
#include <errno.h>
#include <ctype.h>

#include "lexer.h"

static void verror_at(const char *filename, int line_no, int col_no,
                      const char *fmt, va_list ap) {
    fprintf(stderr, "%s:%d:%d: error: ", filename, line_no, col_no);
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    exit(1);
}

static void error_tok(const Token *tok, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    verror_at(tok->filename, tok->line_no, tok->col_no, fmt, ap);
    va_end(ap);
}

static void error_lex(const Lexer *lex, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int col = (int)(lex->p - lex->line_start) + 1;
    verror_at(lex->current_file, lex->current_line, col, fmt, ap);
    va_end(ap);
}

static const char *keywords[] = {
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
    "unsigned", "void", "volatile", "while",
    "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic",
    "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
    "__attribute__", "__asm__", "__volatile__", "__inline__", "__restrict__"
};

static const char *punctuators[] = {
    "%:%:",
    "<<=", ">>=", "...",
    "==", "!=", "<=", ">=", "->", "++", "--", "<<", ">>",
    "&&", "||", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "##",
    "<:", ":>", "<%", "%>", "%:",
};

static bool is_keyword(const Token *tok) {
    size_t count = sizeof(keywords) / sizeof(keywords[0]);
    for (size_t i = 0; i < count; i++) {
        if (strlen(keywords[i]) == (size_t)tok->len &&
            strncmp(tok->loc, keywords[i], tok->len) == 0) {
            return true;
        }
    }
    return false;
}

static int read_punct(const char *p) {
    size_t count = sizeof(punctuators) / sizeof(punctuators[0]);
    for (size_t i = 0; i < count; i++) {
        size_t len = strlen(punctuators[i]);
        if (strncmp(p, punctuators[i], len) == 0)
            return (int)len;
    }
    return ispunct((unsigned char)*p) ? 1 : 0;
}

static int encode_utf8(char *buf, uint32_t c) {
    if (c <= 0x7F) {
        buf[0] = (char)c;
        return 1;
    }
    if (c <= 0x7FF) {
        buf[0] = (char)(0xC0 | (c >> 6));
        buf[1] = (char)(0x80 | (c & 0x3F));
        return 2;
    }
    if (c <= 0xFFFF) {
        buf[0] = (char)(0xE0 | (c >> 12));
        buf[1] = (char)(0x80 | ((c >> 6) & 0x3F));
        buf[2] = (char)(0x80 | (c & 0x3F));
        return 3;
    }
    buf[0] = (char)(0xF0 | (c >> 18));
    buf[1] = (char)(0x80 | ((c >> 12) & 0x3F));
    buf[2] = (char)(0x80 | ((c >> 6) & 0x3F));
    buf[3] = (char)(0x80 | (c & 0x3F));
    return 4;
}

static int hex_val(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('a' <= c && c <= 'f') return c - 'a' + 10;
    if ('A' <= c && c <= 'F') return c - 'A' + 10;
    return -1;
}

static uint32_t read_universal_char(Lexer *lex, const char **pos, int digits) {
    uint32_t c = 0;
    const char *p = *pos;
    for (int i = 0; i < digits; i++) {
        int v = hex_val(p[i]);
        if (v < 0)
            error_lex(lex, "incomplete universal character name");
        c = (c << 4) | v;
    }
    *pos = p + digits;
    return c;
}

static uint32_t read_escaped_char(Lexer *lex, const char **pos, bool *is_ucn) {
    const char *p = *pos;
    *is_ucn = false;

    // Octal escape: \0 .. \777 (up to 3 digits)
    if ('0' <= *p && *p <= '7') {
        uint32_t c = *p++ - '0';
        if ('0' <= *p && *p <= '7') {
            c = (c << 3) + (*p++ - '0');
            if ('0' <= *p && *p <= '7')
                c = (c << 3) + (*p++ - '0');
        }
        *pos = p;
        return c;
    }

    // Hexadecimal escape: \xH...
    if (*p == 'x') {
        p++;
        if (hex_val(*p) < 0)
            error_lex(lex, "invalid hex escape sequence");
        uint32_t c = 0;
        while (hex_val(*p) >= 0) {
            c = (c << 4) + hex_val(*p++);
        }
        *pos = p;
        return c;
    }

    // Universal character names: \uHHHH or \UHHHHHHHH
    if (*p == 'u') {
        p++;
        *is_ucn = true;
        uint32_t c = read_universal_char(lex, &p, 4);
        *pos = p;
        return c;
    }
    if (*p == 'U') {
        p++;
        *is_ucn = true;
        uint32_t c = read_universal_char(lex, &p, 8);
        *pos = p;
        return c;
    }

    // Standard single-character escapes
    char c = *p++;
    *pos = p;
    switch (c) {
    case 'a':  return '\a';
    case 'b':  return '\b';
    case 'e':  return 27;   // GNU ESC extension
    case 'f':  return '\f';
    case 'n':  return '\n';
    case 'r':  return '\r';
    case 't':  return '\t';
    case 'v':  return '\v';
    case '\\': return '\\';
    case '\'': return '\'';
    case '"':  return '"';
    case '?':  return '\?';
    default:
        error_lex(lex, "unknown escape sequence '\\%c'", c);
        return 0;
    }
}

static const char *find_closing_quote(Lexer *lex, const char *p, char quote) {
    while (*p != quote) {
        if (*p == '\n' || *p == '\0')
            error_lex(lex, "unclosed %s literal", quote == '"' ? "string" : "character");
        if (*p == '\\')
            p++;
        p++;
    }
    return p;
}

static Token *new_token(Lexer *lex, TokenKind kind, const char *start, const char *end) {
    Token *tok = calloc(1, sizeof(Token));
    tok->kind = kind;
    tok->loc = start;
    tok->len = (int)(end - start);
    tok->filename = lex->current_file;
    tok->line_no = lex->current_line;
    tok->col_no = (int)(start - lex->line_start) + 1;
    return tok;
}

static Token *read_string_literal(Lexer *lex, const char *start, StrPrefix prefix) {
    const char *p = lex->p + 1; // Skip opening '"'
    const char *end = find_closing_quote(lex, p, '"');

    // Worst-case expansion is 4 bytes per char for UCNs
    char *buf = malloc((end - p) * 4 + 1);
    int len = 0;

    while (p < end) {
        if (*p == '\\') {
            p++;
            bool is_ucn = false;
            uint32_t c = read_escaped_char(lex, &p, &is_ucn);
            if (is_ucn)
                len += encode_utf8(buf + len, c);
            else
                buf[len++] = (char)c;
        } else {
            buf[len++] = *p++;
        }
    }
    buf[len] = '\0';

    lex->p = end + 1;
    Token *tok = new_token(lex, TK_STR, start, lex->p);
    tok->str_prefix = prefix;
    tok->str = buf;
    tok->str_len = len + 1;
    return tok;
}

static Token *read_char_literal(Lexer *lex, const char *start, StrPrefix prefix) {
    const char *p = lex->p + 1; // Skip opening '\''
    if (*p == '\n' || *p == '\0')
        error_lex(lex, "unclosed character literal");

    uint32_t c;
    if (*p == '\\') {
        p++;
        bool is_ucn = false;
        c = read_escaped_char(lex, &p, &is_ucn);
    } else {
        c = (unsigned char)*p++;
    }

    if (*p != '\'')
        error_lex(lex, "multi-character or unclosed character constant");

    lex->p = p + 1;
    Token *tok = new_token(lex, TK_NUM, start, lex->p);
    tok->str_prefix = prefix;
    tok->num_kind = (prefix == STR_NONE) ? NUM_INT : NUM_UINT;
    tok->ival = (prefix == STR_NONE) ? (uint64_t)(int64_t)(int8_t)c : c;
    return tok;
}

static bool is_ident1(unsigned char c) {
    return ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_' || c >= 0x80;
}

static bool is_ident2(unsigned char c) {
    return is_ident1(c) || ('0' <= c && c <= '9');
}

static void parse_int_suffix(Token *tok, const char *p, const char *end) {
    bool is_unsigned = false;
    int long_count = 0;

    while (p < end) {
        if (*p == 'u' || *p == 'U') {
            if (is_unsigned)
                error_tok(tok, "duplicate 'u' suffix in integer constant");
            is_unsigned = true;
            p++;
        } else if (*p == 'l' || *p == 'L') {
            if (long_count > 0)
                error_tok(tok, "invalid 'l' suffix in integer constant");
            if (p + 1 < end && p[1] == p[0]) {
                long_count = 2;
                p += 2;
            } else {
                long_count = 1;
                p++;
            }
        } else {
            error_tok(tok, "invalid suffix \"%.*s\" on integer constant", (int)(end - p), p);
        }
    }

    if (long_count == 2)
        tok->num_kind = is_unsigned ? NUM_ULLONG : NUM_LLONG;
    else if (long_count == 1)
        tok->num_kind = is_unsigned ? NUM_ULONG : NUM_LONG;
    else
        tok->num_kind = is_unsigned ? NUM_UINT : NUM_INT;
}

static void convert_pp_number(Token *tok) {
    const char *p = tok->loc;
    const char *end = tok->loc + tok->len;

    // Check if it is a floating-point constant
    bool is_hex = (tok->len > 2 && p[0] == '0' && (p[1] == 'x' || p[1] == 'X'));
    bool is_float = false;

    for (const char *scan = p; scan < end; scan++) {
        if (*scan == '.') {
            is_float = true;
            break;
        }
        if (!is_hex && (*scan == 'e' || *scan == 'E')) {
            is_float = true;
            break;
        }
        if (is_hex && (*scan == 'p' || *scan == 'P')) {
            is_float = true;
            break;
        }
    }

    if (is_float) {
        char *copy = strndup(p, tok->len);
        char *suffix = NULL;
        errno = 0;
        tok->fval = strtold(copy, &suffix);
        if (errno == ERANGE)
            error_tok(tok, "floating constant out of range");

        if (*suffix == '\0') {
            tok->num_kind = NUM_DOUBLE;
        } else if ((*suffix == 'f' || *suffix == 'F') && suffix[1] == '\0') {
            tok->num_kind = NUM_FLOAT;
        } else if ((*suffix == 'l' || *suffix == 'L') && suffix[1] == '\0') {
            tok->num_kind = NUM_LDOUBLE;
        } else {
            error_tok(tok, "invalid suffix \"%s\" on floating constant", suffix);
        }
        free(copy);
        tok->kind = TK_NUM;
        return;
    }

    // Otherwise parse as an integer constant
    int base = 10;
    if (is_hex) {
        base = 16;
        p += 2;
    } else if (tok->len > 2 && p[0] == '0' && (p[1] == 'b' || p[1] == 'B')) {
        base = 2;
        p += 2;
    } else if (p[0] == '0' && tok->len > 1) {
        base = 8;
    }

    char *copy = strndup(p, end - p);
    char *suffix = NULL;
    errno = 0;
    tok->ival = strtoull(copy, &suffix, base);
    if (errno == ERANGE || suffix == copy)
        error_tok(tok, "invalid or out-of-range integer constant");

    parse_int_suffix(tok, suffix, copy + strlen(copy));
    free(copy);
    tok->kind = TK_NUM;
}

static Token *read_pp_number(Lexer *lex) {
    const char *start = lex->p;
    lex->p++;

    for (;;) {
        if ((*lex->p == 'e' || *lex->p == 'E' || *lex->p == 'p' || *lex->p == 'P') &&
            (lex->p[1] == '+' || lex->p[1] == '-')) {
            lex->p += 2;
        } else if (is_ident2((unsigned char)*lex->p) || *lex->p == '.') {
            lex->p++;
        } else {
            break;
        }
    }

    Token *tok = new_token(lex, TK_PP_NUM, start, lex->p);
    convert_pp_number(tok);
    return tok;
}

static void handle_line_directive(Lexer *lex) {
    const char *p = lex->p + 1; // Skip '#'
    while (*p == ' ' || *p == '\t')
        p++;

    // Handle '#line 123 "file.c"' or GCC '# 123 "file.c"'
    if (strncmp(p, "line", 4) == 0 && isspace((unsigned char)p[4])) {
        p += 4;
        while (*p == ' ' || *p == '\t')
            p++;
    }

    if (isdigit((unsigned char)*p)) {
        char *end_num = NULL;
        int line = (int)strtol(p, &end_num, 10);
        p = end_num;

        while (*p == ' ' || *p == '\t')
            p++;

        if (*p == '"') {
            p++;
            const char *fstart = p;
            while (*p && *p != '"' && *p != '\n')
                p++;
            if (*p == '"') {
                lex->current_file = strndup(fstart, p - fstart);
                p++;
            }
        }
        // Decrement by 1 because consuming the trailing '\n' increments current_line
        lex->current_line = line - 1;
    }

    // Advance to end of directive line
    while (*lex->p && *lex->p != '\n')
        lex->p++;
}

static void join_adjacent_strings(Token *head) {
    for (Token *tok = head; tok && tok->kind != TK_EOF; tok = tok->next) {
        if (tok->kind != TK_STR)
            continue;

        while (tok->next && tok->next->kind == TK_STR) {
            Token *next = tok->next;
            if (tok->str_prefix != STR_NONE && next->str_prefix != STR_NONE &&
                tok->str_prefix != next->str_prefix) {
                error_tok(next, "unsupported non-standard concatenation of string literals");
            }
            if (tok->str_prefix == STR_NONE)
                tok->str_prefix = next->str_prefix;

            int new_len = (tok->str_len - 1) + (next->str_len - 1) + 1;
            char *joined = malloc(new_len);
            memcpy(joined, tok->str, tok->str_len - 1);
            memcpy(joined + tok->str_len - 1, next->str, next->str_len);

            free(tok->str);
            free(next->str);
            tok->str = joined;
            tok->str_len = new_len;
            tok->next = next->next;
            free(next);
        }
    }
}

Token *lex_string(const char *filename, const char *input) {
    Lexer lex = {
        .buf = input,
        .p = input,
        .line_start = input,
        .current_file = filename,
        .current_line = 1,
    };

    Token head = {0};
    Token *cur = &head;
    bool at_bol = true;
    bool has_space = false;

    while (*lex.p) {
        // 1. Newlines
        if (*lex.p == '\n') {
            lex.p++;
            lex.current_line++;
            lex.line_start = lex.p;
            at_bol = true;
            has_space = false;
            continue;
        }

        // 2. Horizontal / vertical whitespace
        if (isspace((unsigned char)*lex.p)) {
            lex.p++;
            has_space = true;
            continue;
        }

        // 3. Preprocessor line markers (# 1 "file.c") at beginning of line
        if (at_bol && *lex.p == '#') {
            handle_line_directive(&lex);
            continue;
        }

        // 4. Stray comments (if input wasn't fully stripped)
        if (strncmp(lex.p, "//", 2) == 0) {
            lex.p += 2;
            while (*lex.p && *lex.p != '\n')
                lex.p++;
            has_space = true;
            continue;
        }
        if (strncmp(lex.p, "/*", 2) == 0) {
            const char *close = strstr(lex.p + 2, "*/");
            if (!close)
                error_lex(&lex, "unclosed block comment");
            for (const char *s = lex.p; s < close + 2; s++) {
                if (*s == '\n') {
                    lex.current_line++;
                    lex.line_start = s + 1;
                    at_bol = true;
                }
            }
            lex.p = close + 2;
            has_space = true;
            continue;
        }

        Token *tok = NULL;

        // 5. Numeric constants (starting with digit or '.' followed by digit)
        if (isdigit((unsigned char)*lex.p) ||
            (*lex.p == '.' && isdigit((unsigned char)lex.p[1]))) {
            tok = read_pp_number(&lex);
        }
        // 6. Prefixed string or character literals (u8", u", U", L", u', U', L')
        else if (strncmp(lex.p, "u8\"", 3) == 0) {
            const char *start = lex.p;
            lex.p += 2;
            tok = read_string_literal(&lex, start, STR_UTF8);
        } else if ((lex.p[0] == 'u' || lex.p[0] == 'U' || lex.p[0] == 'L') &&
                   (lex.p[1] == '"' || lex.p[1] == '\'')) {
            const char *start = lex.p;
            StrPrefix pref = (lex.p[0] == 'u') ? STR_UTF16 :
                             (lex.p[0] == 'U') ? STR_UTF32 : STR_WIDE;
            lex.p += 1;
            tok = (*lex.p == '"') ? read_string_literal(&lex, start, pref)
                                  : read_char_literal(&lex, start, pref);
        }
        // 7. Standard string and character literals
        else if (*lex.p == '"') {
            tok = read_string_literal(&lex, lex.p, STR_NONE);
        } else if (*lex.p == '\'') {
            tok = read_char_literal(&lex, lex.p, STR_NONE);
        }
        // 8. Identifiers and Keywords
        else if (is_ident1((unsigned char)*lex.p)) {
            const char *start = lex.p;
            do {
                lex.p++;
            } while (is_ident2((unsigned char)*lex.p));

            tok = new_token(&lex, TK_IDENT, start, lex.p);
            if (is_keyword(tok))
                tok->kind = TK_KEYWORD;
        }
        // 9. Punctuators and Operators
        else {
            int punct_len = read_punct(lex.p);
            if (punct_len == 0)
                error_lex(&lex, "unexpected character '%c' (0x%02x)",
                          *lex.p, (unsigned char)*lex.p);
            tok = new_token(&lex, TK_PUNCT, lex.p, lex.p + punct_len);
            lex.p += punct_len;
        }

        tok->at_bol = at_bol;
        tok->has_space = has_space;
        at_bol = false;
        has_space = false;

        cur = cur->next = tok;
    }

    Token *eof = new_token(&lex, TK_EOF, lex.p, lex.p);
    eof->at_bol = at_bol;
    cur->next = eof;

    join_adjacent_strings(head.next);
    return head.next;
}

static const char *kind_name(TokenKind k) {
    switch (k) {
    case TK_IDENT:   return "IDENT";
    case TK_PUNCT:   return "PUNCT";
    case TK_KEYWORD: return "KEYWORD";
    case TK_STR:     return "STR";
    case TK_NUM:     return "NUM";
    case TK_EOF:     return "EOF";
    default:         return "UNKNOWN";
    }
}

void dump_lexer(Token* tok) {
    for (; tok; tok = tok->next) {
        printf("%-20s:%-4d:%-3d  %-8s ",
               tok->filename, tok->line_no, tok->col_no, kind_name(tok->kind));

        if (tok->kind == TK_NUM) {
            if (tok->num_kind >= NUM_FLOAT)
                printf("float=%Lg (kind=%d)\n", tok->fval, tok->num_kind);
            else
                printf("int=%llu (kind=%d)\n",
                       (unsigned long long)tok->ival, tok->num_kind);
        } else if (tok->kind == TK_STR) {
            printf("str=\"%s\" (bytes=%d)\n", tok->str, tok->str_len);
        } else if (tok->kind != TK_EOF) {
            printf("'%.*s'\n", tok->len, tok->loc);
        } else {
            printf("\n");
        }
    }
}