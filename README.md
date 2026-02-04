# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

Microlotus is a high-performance Rust library for hash-based SNARKs and novel IOPs over tiny fields. Applications defined over polynomial rings can be arithmetized directly over the same field as their coefficients. As well, implementations of IOPs for proving tiny-field witnesses and ring-multiplications are provided.

# Features

Fields:
- [x] Fermat Prime $\mathbb{Z_{257}}, \mathbb{Z_{65537}}$
    - [x] Odd Prime Tower (Karatsuba, degree 16)
    - [x] Tower Field Extension (Karatsuba, degree 8, 16)
    - [x] Univiarate Extension (degree 16)
- [x] Baby Bear
- [x] Goldilocks
    - [x] Cubic Extension

IOP:
- [x] Sumcheck
    - [x] Zerocheck
- [x] Packed Sumcheck
- [x] SHOUT
    - [x] General d
    - [x] Prefix-Suffix Table
- [x] Ring Multiplication IOP

IOPP:
- [x] FRI
  - [x] Oracle Skipping
  - [x] Batching

PCS:
- [x] Basefold
- [x] Microlotus
- [x] Batched Openings
    - [x] Distinct MLEs, Same Point
    - [x] Distinct MLEs, Distinct Points

SNARK
- [x] Speedy Spartan
    - [x] Basefold PCS Backend
    - [x] Microlotus PCS Backend

Codes:
- [x] Random Foldable Code
    - [x] Pre-built Table
    - [x] ChaCha20 Streaming of Table

Merkle Tree:
- [x] Keccak
- [x] Tree Caching
- [x] Multi-Openings

Compiler
- [x] Circuit DAG Compiler for Tiny Field Circuits

Gadgets
- [x] SWIFFT Compression Function
- [x] Ring Multiplications 
    - [x] $-1$ circulant matrix-vector product
    - [x] NTT

Non Interactive Transcript
- [x] Fiat Shamir

# Build

### Rust flags and Environment Variables


- For perfetto instrumentation, compile with *--features profile* (profiling will cause runtime overhead for large workloads).

- For rayon multithreading, compile with *--features parallel* (Though, minimal multithreading is currently supported).

- Compiling with *RUSTFLAGS="-C target-cpu=native"* for architecture specific optimizations

### Tests

    cargo test --release                       # single threaded
    cargo test --release --features parallel   # multi threaded

### Examples

Examples are provided for core protocols in the *examples* directory. Protocol specific parameters can be passed through the CLI in the following manner

     RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck --release -- --unpacked-log-n 24

Which will output jsonl to the CLI


    Finished `release` profile [optimized] target(s) in 0.05s
     Running `target/release/examples/packed_sumcheck --unpacked-log-n 24`
    {"bench":"packed_sumcheck","unpacked_log_n":24,"fold_direction":"high_to_low","compute_sum_claim":"89.88425ms","relate_packed_and_unpacked_claims":"42ns","prove":"528.245334ms"}

- Builds that specify perfetto call stack instrumentation will generate a .perfetto-trace file that can be drag and dropped into [https://ui.perfetto.dev/](https://ui.perfetto.dev/)
- Proof files are saved as a .bin file.

# Benchmarks 

The scripts directory contains shell scripts for running automated benchmarks on AWS. For example, to collect jsonl formatted benchmarks into a log file, run

    cd microlotus/scripts/pcs_bench
    nohup ./bench_pcs.sh > bench_pcs.log 2>&1 &    



There are also Criterion benchmarks for various utilities.

    cargo bench

# Project Status

- Microlotus is an academic prototype, it should not be used in production.

- Microlotus is currently optimized for single threaded asymptotic performance. Minimal multithreading is supported, however, parallelism is not fully taken advantage of.