# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

# Features

Fields:
- [x] Fermat Prime $\mathbb{Z_{257}}$
- [x] Fermat Tower $\mathbb{Z_{257^{16}}}$
    - [x] Karatsuba Multiplication
- [x] Baby Bear
- [ ] Univiarate Extension

IOP:
- [x] Sumcheck
    - [x] Interleaved + Packing
- [x] Bivariate MLE Check
- [x] Zerocheck
    - [x] Interleaved + Packing
- [x] SHOUT
    - [x] General d
    - [x] Sparse-Dense Sumcheck
- [ ] Packed Sumcheck
 
IOPP:
- [x] FRI
  - [x] Higher Arity Folding

PCS:
- [x] Basefold
- [x] Ring Switched Basefold (FRI-Binius over $\mathbb{Z_{257^{16}}}$)
- [ ] Packed Basefold

SNARK
- [x] Speedy Spartan
    - [x] Preprocesor
    - [x] Basefold Backend
    - [x] Ring Switched Basefold Backend
    - [ ] Packed Basefold Backend

- [ ] Packed Speedy Spartan

Codes:
- [x] Random Foldable Code
    - [x] ChaCha20 Streaming of Table

Merkle Tree:
- [x] Keccak
- [x] Tree Caching

Compiler
- [x] Circuit DAG Compiler API
    - [x] Subfield Arithmetization

Gadgets
- [x] SWIFFT Compression Function

Non Interactive Transcript
- [x] Deterministic Transcript (insecure)
- [ ] Fiat Shamir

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