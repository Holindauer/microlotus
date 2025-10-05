# Microlotus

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

To run all examples under shared parameters,

    cd examples
    ./run_examples.sh