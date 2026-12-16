# Microlotus

![Nelumbo nucifera](nelumbo-nucifera.jpg)
## What it is

With Microlotus, we present the first polynomial commitment scheme that operates natively over tiny fields of characteristic $`not"$ equal to $2$ (e.g. F_3, F_257). We then wrap it in a SNARK and achieve an end-to-end post-quantum, hash-based proof system that can accomodate all prime fields, regardless of how small with no non-native arithmetic or reductions from other fields. One application is to prove lattice primitives such as SWIFFT and Falcon, as they can be directly arithmetized over the native field of their coefficients. 

We are excited to explore what native tiny-field proof systems can enable and welcome contributions from the research community!



## Techniques
Techniques
Microlotus brings together three core techniques:
- Field-agnostic polynomial commitments. We build on BaseFold's Random Foldable Codes to support proofs over extension fields of arbitrary characteristic.
- Packing over odd-characteristic fields. Binius' packing technique is very generic, and applies to extension fields of all characteristics. The problem is that Reed-Solomon codes are not efficient for SNARKs over odd characteristic. By using Random Foldable Codes with Binius, we resolve this issue.
- We construct a tower of extension fields for performing efficient multiplication in extension fields with odd characteristic, which further speeds up the prover.


In addition to these algorithmic techniques, we also implemented a version of speedy spartan that operates over arbitrary primes, including tiny primes. Together, these techniques provide a general-purpose, end-to-end SNARK for tiny fields.


## Ongoing and future work
Our goal with this codebase has been to build a readable, usable, and extensible foundation for research into low-overhead tiny-field SNARKs. So far, we have focused primarily on algorithmic innovations rather than low-level performance optimizations.

We believe there is substantial room for optimization, particularly when specializing the system to concrete applications.

Some open questions we are excited to explore:
- Can native small-field arithmetization make proving SWIFFT or Falcon competitive with existing approaches?
- Can tiny-field SNARKs offer advantages for proving other cryptographic primitives?
- Can we leverage tiny fields to efficiently prove inference for LLMs operating over qualized floating points?
- What other applications could benefit from native tiny-field proofs?

We hope Microlotus serves as a useful starting point for researchers exploring these questions, and we are excited to see what the community builds on top of it.

# Build

The implementation is optimized for single threaded performance, with minimal multithreading available.

**Microlotus is an academic prototype, it should not be used in production.**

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


# Contributors
Hunter Lindauer, Psi Veseley, Ben Fisch, Hadas Zeilberger, 
