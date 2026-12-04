SHELL := /usr/bin/bash

.DEFAULT_GOAL := help
.PHONY: help fmt lint modularity test oracle bench ci clean

help:
	@echo "make fmt        - check Rust formatting"
	@echo "make lint       - run cargo clippy with -D warnings"
	@echo "make modularity - enforce file LOC caps, panic/unsafe bans, crate boundaries"
	@echo "make test       - run workspace unit and integration tests"
	@echo "make oracle     - run offline SymPy differential tests (dev-only)"
	@echo "make bench      - run performance budget smoke benchmarks"
	@echo "make ci         - run full local CI suite"
	@echo "make clean      - remove build artifacts"

fmt:
	@if [ -f Cargo.toml ]; then \
		cargo fmt --all -- --check; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

lint:
	@if [ -f Cargo.toml ]; then \
		cargo clippy --workspace --all-targets -- -D warnings; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

modularity:
	./tools/ci/check_modularity.sh

test:
	@if [ -f Cargo.toml ]; then \
		cargo test --workspace; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

oracle:
	@if [ -d crates/math-oracle ]; then \
		cargo test -p math-oracle -- --nocapture; \
	else \
		echo "[skip] crates/math-oracle not yet initialized"; \
	fi

bench:
	@if [ -f Cargo.toml ]; then \
		cargo bench --workspace --no-run; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

ci: fmt lint modularity test
	@echo "Local CI passed."

clean:
	@if [ -f Cargo.toml ]; then cargo clean; fi
