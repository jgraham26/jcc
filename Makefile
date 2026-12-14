CC = gcc
CFLAGS = -Wall -Wextra -Werror -Og -Iinclude

CPP = jcpp
CPP_FLAGS = -Iinclude -isystem /usr/lib/gcc/x86_64-pc-linux-gnu/16/include/
JCC_FLAGS = -O2

SRC = $(shell find src -name '*.c')
OBJ = $(SRC:.c=.o)

SELF_DIR = build/selfhost
SELF_I   = $(patsubst src/%.c,$(SELF_DIR)/stage1/%.i,$(SRC))
SELF_S   = $(patsubst src/%.c,$(SELF_DIR)/stage1/%.s,$(SRC))
SELF_O   = $(patsubst src/%.c,$(SELF_DIR)/stage1/%.o,$(SRC))

STAGE2_S = $(patsubst src/%.c,$(SELF_DIR)/stage2/%.s,$(SRC))

.PHONY: default clean test selfhost
.PRECIOUS: $(SELF_I) $(SELF_S) $(STAGE2_S)
.SECONDARY: $(SELF_I) $(SELF_S) $(STAGE2_S)

default: jcc

jcc: $(OBJ)
	$(CC) $(CFLAGS) -o $@ $(OBJ)

%.o: %.c
	$(CC) $(CFLAGS) -c $< -o $@

clean:
	rm -rf $(OBJ) jcc test.i test.s test $(SELF_DIR) jcc-self

test: jcc
	$(CPP) -o test.i test.c -isystem /usr/lib/gcc/x86_64-pc-linux-gnu/16/include/
	./jcc $(JCC_FLAGS) test.i test.s
	gcc -o test test.s
	./test

# --- Self-hosting bootstrap test ---
$(SELF_DIR)/stage1/%.i: src/%.c
	@mkdir -p $(dir $@)
	$(CPP) $(CPP_FLAGS) -o $@ $<

$(SELF_DIR)/stage1/%.s: $(SELF_DIR)/stage1/%.i jcc
	./jcc $(JCC_FLAGS) $< $@

$(SELF_DIR)/stage1/%.o: $(SELF_DIR)/stage1/%.s
	$(CC) -c $< -o $@

jcc-self: $(SELF_O)
	$(CC) -o $@ $(SELF_O)

$(SELF_DIR)/stage2/%.s: $(SELF_DIR)/stage1/%.i jcc-self
	@mkdir -p $(dir $@)
	./jcc-self $(JCC_FLAGS) $< $@

selfhost: jcc-self $(STAGE2_S)
	diff -u $(SELF_DIR)/stage1 $(SELF_DIR)/stage2 -x '*.i' -x '*.o'
	@echo "Self-hosting fixed-point check passed!"