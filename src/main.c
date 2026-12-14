#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include <string.h>

#include "ir.h"
#include "opt.h"
#include "lexer.h"
#include "parser.h"
#include "codegen.h"

char* read_file(const char* path) {
    FILE* fp = fopen(path, "rb");
    if (!fp) {
        perror(path);
        exit(1);
    }

    fseek(fp, 0, SEEK_END);
    long size = ftell(fp);
    rewind(fp);

    char* buf = malloc(size + 2);
    if (fread(buf, 1, size, fp) != (size_t)size) {
        perror("fread");
        exit(1);
    }
    if (size == 0 || buf[size - 1] != '\n') buf[size++] = '\n';
    buf[size] = '\0';
    fclose(fp);
    return buf;
}

void print_usage(const char* prog_name, int exit_code) {
    FILE* stream = (exit_code == 0) ? stdout : stderr;
    fprintf(stream,
        "Usage: %s [options] <input.c> <output.s>\n"
        "\n"
        "Compile preprocessed C source code into x86-64 AT&T/GAS assembly.\n"
        "\n"
        "Positional Arguments:\n"
        "  <input.c>           Preprocessed C source file to compile\n"
        "  <output.s>          Destination path for generated x86-64 assembly\n"
        "\n"
        "Optimization Level:\n"
        "  -O0                 Disable all optimizations\n"
        "  -O1                 Enable basic optimizations (default)\n"
        "  -O2                 Enable full optimizations including store forwarding, CSE, and regalloc\n"
        "\n"
        "Optimization Flags (prefix with 'no-' to disable, e.g., -fno-dce):\n"
        "  -ffold-constants    Fold binary operations with constant operands\n"
        "  -fcopy-propagation  Propagate copies and constants within basic blocks\n"
        "  -fforward-stores    Forward non-escaped local stores to subsequent loads\n"
        "  -fcse               Eliminate redundant expressions within basic blocks\n"
        "  -felim-memzero      Remove memzero calls immediately overwritten by a store\n"
        "  -fdce               Remove pure instructions whose results are unused\n"
        "  -fdirect-memory     Fold local variable addresses directly into loads/stores\n"
        "  -fregalloc          Enable linear-scan register allocation\n"
        "\n"
        "Debug & Dump Options (stop after printing the requested stage):\n"
        "  -l                  Dump the lexer token stream and exit\n"
        "  -p                  Dump the parsed AST for each function and exit\n"
        "  -i                  Dump the TAC IR before and after optimization and exit\n"
        "\n"
        "General Options:\n"
        "  -h, --help          Display this help message and exit\n"
        "\n"
        "Example:\n"
        "  gcc -E main.c -o main.i && %s -O2 main.i main.s && gcc main.s -o main\n",
        prog_name, prog_name);
    exit(exit_code);
}

typedef struct {
    const char* in_file;
    const char* out_file;
    bool dump_lex;
    bool dump_parser;
    bool dump_ir;
    OptConfig opt;
} args_t;

void dump_args(args_t* args) {
    printf("in file: %s\n", args->in_file);
    printf("out file: %s\n", args->out_file);
    printf("dump lex: %s\n", (args->dump_lex ? "true" : "false"));
    printf("dump parser: %s\n", (args->dump_parser ? "true" : "false"));
    printf("opt level: -O%d\n", args->opt.opt_level);
}

int main(int argc, char* argv[]) {
    args_t args = {0};
    opt_init_level(&args.opt, 1);

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_usage(argv[0], 0);
        } else if (strcmp(argv[i], "-l") == 0) {
            args.dump_lex = true;
        } else if (strcmp(argv[i], "-p") == 0) {
            args.dump_parser = true;
        } else if (strcmp(argv[i], "-i") == 0) {
            args.dump_ir = true;
        } else if (strcmp(argv[i], "-O0") == 0) {
            opt_init_level(&args.opt, 0);
        } else if (strcmp(argv[i], "-O1") == 0) {
            opt_init_level(&args.opt, 1);
        } else if (strcmp(argv[i], "-O2") == 0) {
            opt_init_level(&args.opt, 2);
        } else if (opt_parse_flag(&args.opt, argv[i])) {
            // Handled by opt_parse_flag
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "Unknown option: %s\n\n", argv[i]);
            print_usage(argv[0], 1);
        } else if (!args.in_file) {
            args.in_file = argv[i];
        } else if (!args.out_file) {
            args.out_file = argv[i];
        } else {
            print_usage(argv[0], 1);
        }
    }

    if (!args.in_file || !args.out_file) {
        print_usage(argv[0], 1);
    }

    char* src = read_file(args.in_file);

    Token* tok = lex_string(args.in_file, src);

    if (args.dump_lex) {
        dump_lexer(tok);
        return 0;
    }

    Obj* prog = parse(tok);

    if (args.dump_parser) {
        for (Obj *fn = prog; fn; fn = fn->next) {
            if (!fn->is_function || !fn->is_definition) continue;
            printf("Function: %s -> ", fn->name);
            print_type(fn->ty->return_ty);
            printf("\n");
            print_ast(fn->body, 1);
        }
        return 0;
    }

    IRFunc* ir = ast_to_tac(prog);

    if (args.dump_ir) {
        printf("before optimization: \n");
        dump_tac(ir);
        printf("after optimization: \n");
        optimize_tac(ir, &args.opt);
        dump_tac(ir);
        return 0;
    }

    optimize_tac(ir, &args.opt);

    FILE* out = fopen(args.out_file, "w");
    if (!out) {
        perror(args.out_file);
        return 1;
    }
    codegen_x86(prog, ir, out, &args.opt);
    fclose(out);

    return 0;
}