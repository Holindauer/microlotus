# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

# Build

### Rust flags and Environment Variables

- For rayon multithreading, compile with *--features parallel* 

- For perfetto instrumentation, compile with *--features profile* . Note that profiling incurrs overhead for large workloads. This flag should be used for performance inspection, rather than benchmarking.

- For both, *--featues "profile,parallel"*

- Compiling with *RUSTFLAGS="-C target-cpu=native"* will result in architecture specific optimizations

### Tests

    cargo test                       # single threaded
    cargo test --features parallel   # multi threaded

### Examples

Single threaded release build

    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release  

Multi threaded release build
        
    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release --features parallel

Release build with perfetto call stack instrumentation

    # profile single threaded
    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release --features profile  

    # profile multi threaded
    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release --featues "profile,parallel" 

# Crate Structure
    .
    ├── core
    │   ├── mod.rs
    │   ├── transcript.rs
    │   └── utils.rs
    ├── field
    │   ├── baby_bear.rs
    │   ├── extension_field.rs
    │   ├── fermat_tower.rs
    │   ├── fermat.rs
    │   ├── field.rs
    │   ├── mod.rs
    │   └── test_macros.rs
    ├── iopp
    │   ├── fri.rs
    │   ├── merkle_tree.rs
    │   ├── mod.rs
    │   └── random_foldable_code.rs
    ├── lib.rs
    ├── pcs
    │   ├── basefold.rs
    │   ├── mod.rs
    │   ├── packed_basefold.rs
    │   ├── pcs.rs
    │   ├── ring_switching.rs
    │   └── tensor_algebra.rs
    ├── snark
    │   ├── circuit.rs
    │   ├── mod.rs
    │   ├── shout.rs
    │   └── speedy_spartan.rs
    └── sumcheck
        ├── interleaved_sumcheck_fri_linear.rs
        ├── interleaved_zerocheck_fri_multilinear.rs
        ├── interleaved_zerocheck_fri.rs
        ├── mlecheck.rs
        ├── mod.rs
        ├── sumcheck.rs
        └── zerocheck.rs

# Benchmarks

To run all examples under shared parameters,

The examples directory contains various one shot protocol binaries. 

### Run All Single Threaded Examples

    cd examples
    ./run_examples.sh --log-n=16 --inv-log-rate=1 --num-fri-queries=10 --multi-threaded=false --profile=false

### Run All Multi Threaded Examples

    cd examples
    ./run_examples.sh --log-n=16 --inv-log-rate=1 --num-fri-queries=10 --multi-threaded=true --profile=false

### PCS Results


| Variant | Threads | MLE Size | Inverse Log Rate | FRI Queries | Commit (ms) | Prove (ms) | Verify (ms) | Proof Size (KB) |
|----------|----------|----------|------------------|----------------|--------------|-------------|--------------|----------------|
| Basefold | ST | 2^16 | 1 | 10 | 211.77 | 206.20 | 1.12 | 171 |
| Basefold PCS | MT | 2^16 | 1 | 10 | 79.21 | 105.38 | 1.13 | 171 |
| Packed Basefold | ST | 2^16 | 1 | 10 | 11.04 | 41.24 | 9.67 | 106 |
| Packed Basefold | MT | 2^16 | 1 | 10 | 11.24 | 41.31 | 9.80 | 106 |

### Zerocheck Results

...

### SNARK Results

...

### Criterion... TODO migrate from other repo