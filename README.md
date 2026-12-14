# jcc

`jcc` is a C-to-x86-64 compiler written in C. It translates preprocessed C source code into position-independent x86-64 AT&T/GAS assembly targeting the System V AMD64 ABI on Linux.

## Features

- **Lexer (`lexer.c`)**: Tokenizes C keywords, identifiers, integer constants (decimal, octal, hex, binary, and `u`/`l`/`ll` suffixes), floating-point constants (`float`, `double`, `long double`), character/string literals (including UTF-8/16/32 prefixes, octal/hex escapes, UCNs, and adjacent string concatenation), and preprocessor `#line` markers.
- **Parser & Type Checker (`parser.c`)**:
  - Recursive-descent parser supporting structs, unions, anonymous struct/union members, bitfields, enums, `typedef`, pointers, multi-dimensional and unsized arrays, designated initializers (including GNU `[start ... end]` array ranges), compound literals, and GNU statement expressions (`({...})`).
  - Full control flow (`if`/`else`, `for`, `while`, `do`/`while`, `switch`/`case`/`default`, `goto`, `break`, `continue`).
  - System V AMD64 variadic builtins (`__builtin_va_list`, `__builtin_va_start`, `__builtin_va_arg`, `__builtin_va_copy`, `__builtin_va_end`).
  - GCC attributes (`packed`, `aligned`) and `__asm__("symbol")` label renaming.
- **Three-Address Code IR & Optimizer (`ir.c`, `opt.c`)**:
  - Lowers the typed AST into a doubly-linked TAC intermediate representation.
  - Multi-pass optimization pipeline: no-op cast elimination, basic-block copy and constant propagation, escape-aware store-to-load forwarding and dead-store elimination, local common subexpression elimination (CSE), constant folding, redundant `memzero` elimination, and dead code elimination (DCE).
- **x86-64 Code Generator (`codegen.c`)**:
  - Linear-scan register allocator across caller-saved (`%rsi`, `%r8`–`%r11`) and callee-saved (`%rbx`, `%r12`–`%r15`) registers with loop live-range extension and stack spilling.
  - Direct `%rbp`-relative addressing for non-escaped local variables and direct `@PLT` calls for external functions.
  - PIE-compatible `@GOTPCREL(%rip)` and `(%rip)`-relative addressing, SSE scalar floating-point codegen, and 16-byte (or custom) stack alignment.

## Project Structure

```text
.
├── main.c       # CLI driver and pipeline orchestration
├── lexer.c      # Tokenizer and literal/line-directive handling
├── parser.c     # Recursive-descent parser, type system, and AST printer
├── ir.c         # AST-to-TAC lowering, IR dumper, and optimization passes
├── opt.c        # Optimization level configuration and -f flag parsing
└── codegen.c    # Linear-scan register allocation and x86-64 assembly emission
```

## Building

Compile the compiler with `gcc` or `clang`:

```bash
gcc -O2 -Wall -Wextra main.c lexer.c parser.c ir.c opt.c codegen.c -o jcc
```

## Usage

`jcc` expects preprocessed C input. Run your preprocessor first (or combine it with `jcc` and `gcc` to assemble and link):

```bash
# 1. Preprocess C source
gcc -E input.c -o input.i

# 2. Compile to x86-64 assembly
./jcc input.i output.s

# 3. Assemble and link into a native executable
gcc output.s -o app
```

### Debugging Flags

| Flag | Description |
| :--- | :--- |
| `-l` | Dump the token stream from the lexer and exit |
| `-p` | Dump the parsed AST for each function definition and exit |
| `-i` | Dump the TAC IR before and after optimization passes and exit |

Example:

```bash
./jcc input.i output.s -i
```