# Working in this repository

## Context

- This repository builds `biodivine-lib-bdd`, a Rust library of binary decision diagrams (BDDs).
  `README.md` is the user-facing overview, and `src/tutorial` contains the tutorials that are part
  of the API documentation.
- The library is published on crates.io and used by other projects, so the public API should stay
  compatible. Deprecate items instead of removing them.
- Every `Bdd` owns its nodes in a single vector. There is no shared node storage and no global
  state, which makes the BDDs easy to serialize and to send between threads.

## Organization

- The main types are declared in `src/lib.rs`. Their methods are in the `src/_impl_*.rs` modules,
  and the methods of `Bdd` are in `src/_impl_bdd`, with one module for each group of operations.
- The public modules are `boolean_expression` (expressions and their parser), `op_function`
  (functions for the `apply` algorithms), `random_sampling` and `tutorial`.
- Unit tests are placed in the module that they test. Larger scenarios, including the fuzzing tests,
  are in `src/_test_bdd`. Test data is in `res`, and it is not published with the crate.

## Features and dependencies

- `serde` (disabled by default) implements serialization of the public types.
- The library must compile for `wasm32-unknown-unknown`, so every dependency must support this target.
  In particular, `rand` is used without its default features, because they include `getrandom`. The
  library only uses random number generators provided by the caller. Tests and examples can use the
  default features of `rand`, so only a build without them (`make wasm`) detects a mistake.

## Checks

- After each non-trivial change, run `make lint` and `make test`. Before the change is finished, run
  `make verify`, which also checks the documentation, WebAssembly and the minimum supported Rust
  version. It needs the `wasm32-unknown-unknown` target and the `1.88.0` toolchain from `rustup`.
- The minimum supported Rust version is declared in `Cargo.toml`, `Makefile` and both the build and
  the release workflow. Change all of them together.
- If a method can panic, its documentation should explain when.
