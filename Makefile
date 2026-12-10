CC ?= cc
UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)

ARCH_FLAGS ?=
ifeq ($(UNAME_S),Darwin)
  ifeq ($(UNAME_M),arm64)
    CC := /usr/bin/clang
    ARCH_FLAGS := -mcpu=apple-m1
  endif
endif

CFLAGS ?= -O3 $(ARCH_FLAGS) -std=c11 -Wall -Wextra -Werror
BUILD_DIR := build
BIN := $(BUILD_DIR)/c11_bezout_vs_tparam_256_384

LAKE := $(shell command -v lake 2>/dev/null || echo /opt/homebrew/bin/lake)
TECTONIC := $(shell command -v tectonic 2>/dev/null || echo /opt/homebrew/bin/tectonic)
SAGE := $(shell command -v sage 2>/dev/null || echo $(HOME)/.local/bin/sage)

.PHONY: all build lean paper sage audit-lean clean

all: build lean paper

build: $(BIN)

$(BIN): src/c11_bezout_vs_tparam_256_384.c
	mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -o $@ $<

lean:
	cd lean4 && $(LAKE) build

audit-lean:
	cd lean4 && $(LAKE) build AuditAxioms 2>&1 | tee /tmp/lean_audit_repo2.log
	@! grep -E "sorryAx|ofReduceBool" /tmp/lean_audit_repo2.log
	@rm -f /tmp/lean_audit_repo2.log

paper:
	cd paper && $(TECTONIC) paper.tex

sage: build
	C11_BIN="$(CURDIR)/$(BIN)" "$(SAGE)" sage/t4_radical_free_and_families.sage
	rm -f sage/*.sage.py *.sage.py

clean:
	rm -rf $(BUILD_DIR) sage/*.sage.py *.sage.py
