# Benchmarks 

These benchmarks were collected on an Apple M4 Max with 48 GB of RAM as one-shot program executions using [tracing-profile](https://github.com/IrreducibleOSS/tracing-profile). 

Note that tracing-profile incurrs some runtime overhead for highly instrumented programs. These benchmarks were collected with the *--features profile* disabled. As such, the only instrumentation is for public API calls within each main function.

Also note, all times are exlusively for **single threaded** execution.

# PCS

PCS benchmarks all use random foldable codes, and fermat prime field towers as invariant paremters.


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

# IOP 

# SNARK