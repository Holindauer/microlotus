# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)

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
- [x] Packed Sumcheck
 
IOPP:
- [x] FRI
  - [x] Higher Arity Folding

PCS:
- [x] Basefold
- [x] FRI-Binius
- [ ] Packed Basefold

SNARK
- [x] Speedy Spartan
    - [x] Preprocesor
    - [x] Basefold Backend
    - [x] FRI-Binius Backend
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

These benchmarks were collected on an Apple M4 Max with 48 GB of RAM as one-shot program executions using [tracing-profile (perfetto)](https://github.com/IrreducibleOSS/tracing-profile). 

Note that perfetto incurrs some runtime overhead for highly instrumented programs. These benchmarks were collected with *--features profile* disabled. As such, the only instrumentation is for public API calls within each main function.

Also note, all times are exclusively for **single threaded** execution. As well, all benchmarks use**random foldable codes**, and **fermat prime field towers** as invariant paremters.

### PCS Benchmarks

To re-execute pcs benchmarks, run the [examples/pcs/run.sh](pcs/run.sh).

Invariant Parameters:
- Fermat Tower Field (Degree 16 Extension)
- Random Folable Codes w/ Inverse Log Rate 1
- 10 FRI Queries

| Protocol | Commit (ms) | Prove (ms) | Verify (ms) | Proof-Size (KB) | MLE Vars 
| -- | -- | -- | -- |  -- | -- |  
|Basefold | 1.03 | 1.83 | 0.452 | 54 | 8 
|Basefold | 200.91 | 184.63 | 1.05 | 170 | 16 
|Basefold | 75840 | 49860 | 2.07| 348 |  24 
|FRI-Binius | 0.052 | 0.300 | 0.210 | 20 | 8 
|FRI-Binius | 14.86 | 30.33 | 8.40 | 106 | 16 
|FRI-Binius | 3870 | 6240 | 1740 | 253  | 24

**Collected: November 22, 2025**.

### SNARK Benchmarks

Circuits are arbitrary valid programs.

To re-execute snark benchmarks, run the [examples/snark/run.sh](snark/run.sh).

Note: if benchmarks are missing for certain parameter choices, it is likely that those parameter choices are currently infeasible due to memory bottlenecks. Generally, this impacts SNARK proofs with the Basefold PCS backend before FRI-Binius due to the reduced prover work load compared to Basefold. 

| Protocol | PCS | Log Gates| Shout d | Pre-Process |Commit (ms) | Prove (ms) | Verify (ms) | Proof-Size (KB)  
| -- | -- | -- | -- | -- | -- |  -- | -- | -- |
| SpeedySpartan | FRI-Binius | 8 | 1 | 58.09 | 0.052 | 84.86 |  8.33 | 160
| SpeedySpartan | FRI-Binius | 8 | 2 | 8.09 | 0.073 | 24.95 | 2.91 | 180 
| SpeedySpartan | FRI-Binius | 8 | 4 | 4.30 | 0.74 | 24.78 | 3.13 | 242
| SpeedySpartan | FRI-Binius | 12 | 1 | 15980 | 0.580 | 20010 | 1790 | 359
| SpeedySpartan | FRI-Binius | 12 | 2 | 385.48 | 0.575 | 778.59 | 62.60 | 402
| SpeedySpartan | FRI-Binius | 12 | 3 | 138.25 | 0.563 | 401.77 | 26.92 | 468
| SpeedySpartan | FRI-Binius | 12 | 4 | 91.39 | 0.566 | 349.05 | 20.42 | 540
| SpeedySpartan | FRI-Binius | 12 | 6 | 67.67 | 0.588 | 372.84 | 17.58 | 690
| SpeedySpartan | FRI-Binius | 16 | 1 | 
| SpeedySpartan | FRI-Binius | 16 | 2 | 35260 | 11.03 | 44100 | 3710 | 710
| SpeedySpartan | FRI-Binius | 16 | 4 | 5810 | 10.85 | 8630 | 484.99 | 951
| SpeedySpartan | FRI-Binius | 16 | 8 | 3800 | 11.20 | 8550 | 272.58 | 1400

**Collected: November 26, 2025**.

| Protocol | PCS | Log Gates| Shout d | Pre-Process |Commit (ms) | Prove (ms) | Verify (ms) | Proof-Size (KB)  
| -- | -- | -- | -- | -- | -- |  -- | -- | -- |
| SpeedySpartan | Basefold | 8 | 1 | 797.09 | 0.563 | 256.40 |  2.52 | 265
| SpeedySpartan | Basefold| 8 | 2 | 103.28 | 0.574 | 40.29 | 2.25 | 325
| SpeedySpartan | Basefold| 8 | 4 | 54.03 | 0.637 | 30.21 | 3.30 | 468
| SpeedySpartan | Basefold | 12 | 1 | 316230 | 11.49 | 71760 | 216.74 | 510
| SpeedySpartan | Basefold | 12 | 2 | 7490 | 11.27 | 2320 | 8.96 | 609
| SpeedySpartan | Basefold | 12 | 3 | 2570 | 11.14 | 1000 | 9.16 | 731
| SpeedySpartan | Basefold | 12 | 4 | 1630 | 11.34 | 752.53 | 9.39 | 858
| SpeedySpartan | Basefold | 12 | 6 | 1180 | 11.13 | 684.40 | 10.92 | 1100 
| SpeedySpartan | Basefold | 16 | 1 |
| SpeedySpartan | Basefold | 16 | 2 | 652150 | 210.07 | 166650 | 634.83 | 978
| SpeedySpartan | Basefold | 16 | 4 | 69310 | 206.51 | 21270 | 85.30 | 1300
| SpeedySpartan | Basefold | 16 | 8 | 31430 | 205.10 | 14940 | 79.53 | 2100

**Collected: November 26, 2025**.

### Sumcheck

To re-execute sumcheck benchmarks, run the [examples/sumcheck/run.sh](microlotus/examples/sumcheck/run.sh).

| Protocol | Log N | Compute Sum (ms) | Prove (ms) | Folding Direction | Field
| -- | -- | -- | -- | -- | --
| Bivariate MLE-Check | 8 | 3.14 | 19.51 | high to low | Fermat Tower
| Bivariate MLE-Check | 8 | 2.60 | 23.51 | low to high | Fermat Tower
| Bivariate MLE-Check | 12 | 40.42 | 257.68 | high to low | Fermat Tower
| Bivariate MLE-Check | 12 | 38.54 | 254.86 | low to high | Fermat Tower
| Bivariate MLE-Check | 16 | 615.71 | 4120 | high to low | Fermat Tower
| Bivariate MLE-Check | 16 | 612.53 | 4100 | low to high | Fermat Tower
| Bivariate MLE-Check | 20 | 9810 | 65810 | high to low | Fermat Tower
| Bivariate MLE-Check | 20 | 9840 | 66080 | low to high | Fermat Tower

| Protocol | Log N | Compute Sum (ms) | Prove (ms) | Folding Direction | Field
| -- | -- | -- | -- | -- | -- |
| Bivariate MLE-Check | 8 | 1.98 | 12.51 | high to low | Fermat Univariate Extension
| Bivariate MLE-Check | 8 | 1.80 | 11.87 | low to high | Fermat Univariate Extension
| Bivariate MLE-Check | 12 | 19.72 | 120.32| high to low | Fermat Univariate Extension
| Bivariate MLE-Check | 12 | 18.64 | 119.69 | low to high | Fermat Univariate Extension
| Bivariate MLE-Check | 16 | 288.44 | 1900 | high to low | Fermat Univariate Extension
| Bivariate MLE-Check | 16 | 288.49 | 1950 | low to high | Fermat Univariate Extension
| Bivariate MLE-Check | 20 | 4570  | 30680 | high to low | Fermat Univariate Extension
| Bivariate MLE-Check | 20 | 4640 | 31010 | low to high | Fermat Univariate Extension

| Protocol | Log N | Compute Sum (ms) | Relate Packed and Unpacked Claims (ms) | Prove (ms) | Folding Direction | Field
| -- | -- | -- | -- | -- | -- | -- |
| Packed Sumcheck | 8 | 0.164 | 0.0048 | 1.23 | high to low | Fermat Univariate Extension
| Packed Sumcheck | 8 | 0161 | 0.0049 | 1.21 | low to high | Fermat Univariate Extension
| Packed Sumcheck | 12 | 1.41 | 0.0040 | 11.52| high to low | Fermat Univariate Extension
| Packed Sumcheck | 12 | 1.40 | 0.0043 | 11.41 | low to high | Fermat Univariate Extension
| Packed Sumcheck | 16 | 20.83 | 0.0046 | 115.02 | high to low | Fermat Univariate Extension
| Packed Sumcheck | 16 | 20.50 | 0.0036 | 115.66 | low to high | Fermat Univariate Extension
| Packed Sumcheck | 20 | 296.96 | 0.0059 | 1830 | high to low | Fermat Univariate Extension
| Packed Sumcheck | 20 | 299.20 | 0.0057 | 1850 | low to high | Fermat Univariate Extension

**Collected: November 27, 2025**

(Interleaved) Zerocheck-FRI Params:
- Inv Log Rate: 1
- Num FRI Queries: 10 
- Fermat Tower

| Protocol | Log N | Commit (ms) | Prove (ms) | Verify (ms) | Proof Size (KB)
| -- | -- | -- | -- | -- | -- |
| Interleaved Zerocheck-FRI | 8 | 3.54 | 5.44 | 2.19 | 160 
| Interleaved Zerocheck-FRI | 12 | 49.25 | 37.90 | 2.09 | 310 
| Interleaved Zerocheck-FRI | 16 | 597.85 | 515.87 | 3.21 | 506
| Interleaved Zerocheck-FRI | 20 | 11800 | 8420 | 4.30 | 748

| Protocol | Log N | Commit (ms) | Prove (ms) | Verify (ms) | Proof Size (KB)
| -- | -- | -- | -- | -- | -- |
| Zerocheck + FRI | 8 | 3.37 | 6.07 | 2.02 | 164
| Zerocheck + FRI | 12 | 43.21 | 45.17 | 2.18 | 315
| Zerocheck + FRI | 16 | 608.37 | 671.77 | 3.30 | 512
| Zerocheck + FRI | 20 | 11950 | 10920 | 4.81 | 756


# Software Architecture

Refer to the [ARCHITECTURE.md](ARCHITECTURE.md) for specifics.