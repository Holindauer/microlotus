# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

Mircolotus is a high performance SNARK library written in Rust, enabling efficient arithemtization of lattice primitives defined over small prime fields. It enables protocols such as the SWIFFT compression function and LM08 signatures to be arithmetized directly over their native field without needing to represent their field's modulo operator in circuit logic. This gives rise to circuits with a smaller gate count overall. 

The cryptographic backend is a SpeedySpartan prover instantiated with the FRI-Binius PCS. Microlotus instantiates FRI-Binius without the additive NTT, using random foldable codes as the underlying encoding scheme. This enables small prime field multilinear openings that leverage the packing/ring-switching techniques of DP24. Beyond the main SNARK prover, microlotus also provides protocol level optimizations for fast sumchecks and PCS proofs with packing.

# Features

Fields:
- [x] Fermat Prime $\mathbb{Z_{257}}$
- [x] Fermat Tower $\mathbb{Z_{257^{16}}}$
    - [x] Karatsuba Multiplication
- [x] Baby Bear
- [x] Univiarate Extension

IOP:
- [x] Sumcheck
    - [x] Interleaved + Packing
- [x] Bivariate MLE Check
- [x] Zerocheck
    - [x] Interleaved + Packing
- [x] SHOUT
    - [x] General d
    - [x] Sparse-Dense Sumcheck
    - [x] Prefix-Suffix Table
- [x] Packed Sumcheck
 
IOPP:
- [x] FRI
  - [x] Oracle Skipping

PCS:
- [x] Basefold
- [x] FRI-Binius
- [ ] Packed Basefold
- [x] Batched Openings
    - [x] Distinct MLEs, Same Point
    - [x] Distinct MLEs, Distinct Points

SNARK
- [x] Speedy Spartan
    - [x] Preprocesor
    - [x] Basefold Backend
    - [x] FRI-Binius Backend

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

To run automated criterion benchmarks, run [microlotus/scripts/bench.sh](microlotus/scripts/bench.sh). This will save results for criterion groups as *.jsonl* files.

    cd microlotus/scripts
    ./bench.sh

To create a human readable printout, run [microlotus/scripts/bench.py](microlotus/scripts/bench.py) once *.jsonl* files have been created. This will parse those files into pandas dataframes.

    cd microlotus/scripts
    ./bench.sh

[BENCHMARK.md](BENCHMARK.md) contains prior collected benchmarks as one shot program executions. However this has been repalced by automated benches and will soon be deprecated.

# Software Architecture

Refer to the [ARCHITECTURE.md](ARCHITECTURE.md) for specifics.
