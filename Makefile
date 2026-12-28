# Convenience entry points for building and checking this repository. Everything here is also
# runnable by hand.
.PHONY: help build test lint docs wasm msrv verify

# The minimum supported Rust version (`rust-version` in `Cargo.toml`).
MSRV := 1.88.0

help:
	@echo "make build    build the crate with and without the optional features"
	@echo "make test     run the test suite with and without the optional features"
	@echo "make lint     cargo fmt --check and cargo clippy (warnings denied)"
	@echo "make docs     build the documentation (warnings denied) with KaTeX and Mermaid support"
	@echo "make wasm     check that the crate compiles for wasm32-unknown-unknown"
	@echo "make msrv     run the test suite with the minimum supported Rust version ($(MSRV))"
	@echo "make verify   run all of the above"

build:
	cargo build --all-features
	cargo build --no-default-features

test:
	cargo test --all-features
	cargo test --no-default-features

lint:
	cargo fmt --all -- --check
	cargo clippy --all-targets --all-features -- -D warnings
	cargo clippy --all-targets --no-default-features -- -D warnings

# The documentation with all features is built last, so that it is the one left in `target/doc`.
docs:
	RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --no-default-features
	RUSTDOCFLAGS="-D warnings --html-in-header ./res/docs-head.html" cargo doc --no-deps --all-features

# Needs the target from `rustup target add wasm32-unknown-unknown`. The CI also checks `wasm32-wasip1`.
wasm:
	cargo check --target wasm32-unknown-unknown
	cargo check --target wasm32-unknown-unknown --all-targets --all-features

# Needs the toolchain from `rustup toolchain install $(MSRV)`.
msrv:
	cargo +$(MSRV) check --no-default-features
	cargo +$(MSRV) test --all-features

verify: lint build test docs wasm msrv
