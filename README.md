# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

Microlotus is a high performance SNARK library written in Rust, enabling efficient arithemtization of lattice primitives defined over small prime fields. It enables protocols such as the SWIFFT compression function and LM08 signatures to be arithmetized directly over their native field without needing to represent their field's modulo operator in circuit logic. This gives rise to circuits with a smaller gate count overall. 

The cryptographic backend is a SpeedySpartan prover instantiated with the FRI-Binius PCS. Microlotus instantiates FRI-Binius without the additive NTT, using random foldable codes as the underlying encoding scheme. This enables small prime field multilinear openings that leverage the packing/ring-switching techniques of DP24. Beyond the main SNARK prover, microlotus also provides protocol level optimizations for fast sumchecks and PCS proofs with packing.

# Features

Fields:
- [x] Fermat Prime $\mathbb{Z_{257}}$, $\mathbb{Z_{65537}}$
- [x] Fermat Tower $\mathbb{Z_{257^{16}}}$, $\mathbb{Z_{257^{8}}}$, $\mathbb{Z_{65537^{16}}}$, $\mathbb{Z_{65537^{8}}}$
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
  - [x] Batching

PCS:
- [x] Basefold
- [x] FRI-Binius
- [x] Batched Openings
    - [x] Distinct MLEs, Same Point
    - [x] Distinct MLEs, Distinct Points (HyperPlonk Algorithm 4)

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
    - [x] Small Field Arithmetization

Gadgets
- [x] SWIFFT Compression Function

Non Interactive Transcript
- [x] Fiat Shamir (merlin)

# Build

### Rust flags and Environment Variables

- For rayon multithreading, compile with *--features parallel* 

- For perfetto instrumentation, compile with *--features profile* . Note that profiling incurrs overhead for large workloads. This flag should be used for performance inspection, rather than benchmarking.

- For both, *--featues "profile,parallel"*

- Compiling with *RUSTFLAGS="-C target-cpu=native"* will result in architecture specific optimizations

### Tests

    cargo test --release                       # single threaded
    cargo test --release --features parallel   # multi threaded

### Examples

Single threaded release build

    RUSTFLAGS="-C target-cpu=native" cargo run --example swifft_snark --release  

Multi threaded release build
        
    RUSTFLAGS="-C target-cpu=native" cargo run --example swifft_snark --release --features parallel

Release build with perfetto call stack instrumentation. This will generate a .perfetto-trace file that can be dragged and dropped into [https://ui.perfetto.dev/](https://ui.perfetto.dev/)

Note that large call stacks may not display in perfetto UI. 

    # profile single threaded
    RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release --features profile  

    # profile multi threaded
    RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release --features "profile,parallel" 

The proof will be saved as a .bin file.

Also note that snark proofs can be passed in rust flags (-- --features) to specify the pcs batching style, number of fri queries, inverse log rate for ecoding, oracle skip setting, etc.

# Benchmarks 

To run automated criterion benchmarks, run [microlotus/scripts/bench_criterion.sh](microlotus/scripts/bench_criterion.sh).

    cd microlotus/scripts
    ./bench_criterion.sh

To run automated one shot macro benchmark, run the *bench_one_shot.sh* script in [microlotus/scripts/m4_max/bench_one_shot.sh](microlotus/scripts/m4_max/bench_one_shot.sh)

    cd microlotus/scripts/m4_max
    ./bench_one_shot.sh

Prior benchmarks on various architectures can be found:

- [microlotus/scripts/m4_max/bench.log](microlotus/scripts/m4_max/bench.log)
- [microlotus/scripts/r7iz.8xlarge/bench.log](microlotus/scripts/r7iz.8xlarge/bench.log)
 
# Software Architecture

Refer to the [ARCHITECTURE.md](ARCHITECTURE.md) for specifics.
