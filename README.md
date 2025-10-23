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

# Benchmarks

The examples directory contains standalone binaries for end invocations of the protocols implemented in this library.

To run all examples under shared parameters,

### Run All Single Threaded Examples

    cd examples
    ./run_examples.sh --log-n=16 --inv-log-rate=1 --num-fri-queries=10 --multi-threaded=false --profile=false

### Run All Multi Threaded Examples

    cd examples
    ./run_examples.sh --log-n=16 --inv-log-rate=1 --num-fri-queries=10 --multi-threaded=true --profile=false

# Software Architecture

Refer to the [ARCHITECTURE.md](ARCHITECTURE.md) for specifics.