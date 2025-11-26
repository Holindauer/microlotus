# Benchmarks 

These benchmarks were collected on an Apple M4 Max with 48 GB of RAM as one-shot program executions using [tracing-profile](https://github.com/IrreducibleOSS/tracing-profile). 

Note that tracing-profile incurrs some runtime overhead for highly instrumented programs. These benchmarks were collected with *--features profile* disabled. As such, the only instrumentation is for public API calls within each main function.

Also note, all times are exclusively for **single threaded** execution.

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

# SNARK

Circuits are arbitrary valid programs.


| Protocol | PCS | Log Gates| Shout d | Pre-Process |Commit (ms) | Prove (ms) | Verify (ms) | Proof-Size (KB)  
| -- | -- | -- | -- | -- | -- |  -- | -- | -- |
| SpeedySpartan | FRI-Binius | 8 | 1 | 58.09 | 0.052 | 84.86 |  8.33 | 160
| SpeedySpartan | FRI-Binius | 8 | 2 | 8.09 | 0.073 | 24.95 | 2.91 | 180 
| SpeedySpartan | FRI-Binius | 8 | 4 | 4.30 | 0.74 | 24.78 | 3.13 | 242
| SpeedySpartan | Basefold | 8 | 1 | 797.09 | 0.563 | 256.40 |  2.52 | 265
| SpeedySpartan | Basefold| 8 | 2 | 103.28 | 0.574 | 40.29 | 2.25 | 325
| SpeedySpartan | Basefold| 8 | 4 | 54.03 | 0.637 | 30.21 | 3.30 | 468
| SpeedySpartan | FRI-Binius | 12 | 1 | 15980 | 0.580 | 20010 | 1790 | 359
| SpeedySpartan | FRI-Binius | 12 | 2 | 385.48 | 0.575 | 778.59 | 62.60 | 402
| SpeedySpartan | FRI-Binius | 12 | 3 | 138.25 | 0.563 | 401.77 | 26.92 | 468
| SpeedySpartan | FRI-Binius | 12 | 4 | 91.39 | 0.566 | 349.05 | 20.42 | 540
| SpeedySpartan | FRI-Binius | 12 | 6 | 67.67 | 0.588 | 372.84 | 17.58 | 690
| SpeedySpartan | Basefold | 12 | 1 | 316230 | 11.49 | 71760 | 216.74 | 510
| SpeedySpartan | Basefold | 12 | 2 | 7490 | 11.27 | 2320 | 8.96 | 609
| SpeedySpartan | Basefold | 12 | 3 | 2570 | 11.14 | 1000 | 9.16 | 731
| SpeedySpartan | Basefold | 12 | 4 | 1630 | 11.34 | 752.53 | 9.39 | 858
| SpeedySpartan | Basefold | 12 | 6 | 1180 | 11.13 | 684.40 | 10.92 | 1100 
