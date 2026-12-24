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
	@echo "make wasm     build the crate for wasm32-unknown-unknown"
	@echo "make msrv     run the test suite with the minimum supported Rust version ($(MSRV))"
	@echo "make verify   run all of the above"

build:
	cargo build --all-features
	cargo build

test:
	cargo test --all-features
	cargo test

lint:
	cargo fmt --check
	cargo clippy --all-targets --all-features -- -D warnings
	cargo clippy --all-targets -- -D warnings

# The documentation with all features is built last, so that it is the one left in `target/doc`.
docs:
	RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
	RUSTDOCFLAGS="-D warnings --html-in-header ./res/docs-head.html" cargo doc --no-deps --all-features

wasm:
	cargo build --target wasm32-unknown-unknown
	cargo build --target wasm32-unknown-unknown --features serde

msrv:
	cargo +$(MSRV) test --all-features
	cargo +$(MSRV) check

verify: lint build test docs wasm msrv
