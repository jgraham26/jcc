CC = gcc
CFLAGS = -Wall -Wextra -Werror -Og -Iinclude

SRC = $(shell find src -name '*.c')
OBJ = $(SRC:.c=.o)

.PHONY: default clean test

default: jcc

jcc: $(OBJ)
	$(CC) $(CFLAGS) -o $@ $(OBJ)

%.o: %.c
	$(CC) $(CFLAGS) -c $< -o $@

clean:
	rm -f $(OBJ) jcc

test: jcc
	jcpp -o test.i test.c -isystem /usr/lib/gcc/x86_64-pc-linux-gnu/16/include/
	./jcc test.i test.s
	gcc -o test test.s
	./test