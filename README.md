# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

Microlotus is a high-performance Rust library for hash-based SNARKs and novel IOPs over tiny fields of characteristic $`\not=2`$. Lattice primitives defined over polynomial rings are arithmetized over the native field of their coefficients.

The implementation is optimized for single threaded performance, with minimal multithreading available.

**Microlotus is an academic prototype, it should not be used in production.**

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

