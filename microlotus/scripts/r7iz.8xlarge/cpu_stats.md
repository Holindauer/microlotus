~$ lscpu
    Architecture:                x86_64
      CPU op-mode(s):            32-bit, 64-bit
      Address sizes:             46 bits physical, 48 bits virtual
      Byte Order:                Little Endian
    CPU(s):                      32
      On-line CPU(s) list:       0-31
    Vendor ID:                   GenuineIntel
      Model name:                Intel(R) Xeon(R) Gold 6455B
        CPU family:              6
        Model:                   143
        Thread(s) per core:      2
        Core(s) per socket:      16
        Socket(s):               1
        Stepping:                8
        BogoMIPS:                6000.00
        Flags:                   fpu vme de pse tsc msr pae mce cx8 apic sep mtrr pge mca cmov pat pse36 clflush mmx fxsr sse sse2 ss ht syscall nx pdpe1gb rdtscp lm constant_tsc arch_perfmon rep_good nopl xtopology nonstop_tsc cpuid aperfmperf tsc_
                                 known_freq pni pclmulqdq monitor ssse3 fma cx16 pdcm pcid sse4_1 sse4_2 x2apic movbe popcnt tsc_deadline_timer aes xsave avx f16c rdrand hypervisor lahf_lm abm 3dnowprefetch cpuid_fault ssbd ibrs ibpb stibp ibrs_enha
                                 nced fsgsbase tsc_adjust bmi1 avx2 smep bmi2 erms invpcid avx512f avx512dq rdseed adx smap avx512ifma clflushopt clwb avx512cd sha_ni avx512bw avx512vl xsaveopt xsavec xgetbv1 xsaves avx_vnni avx512_bf16 wbnoinvd ida
                                  arat avx512vbmi umip pku ospke waitpkg avx512_vbmi2 gfni vaes vpclmulqdq avx512_vnni avx512_bitalg tme avx512_vpopcntdq rdpid cldemote movdiri movdir64b md_clear serialize amx_bf16 avx512_fp16 amx_tile amx_int8 flus
                                 h_l1d arch_capabilities
    Virtualization features:     
      Hypervisor vendor:         KVM
      Virtualization type:       full
    Caches (sum of all):         
      L1d:                       768 KiB (16 instances)
      L1i:                       512 KiB (16 instances)
      L2:                        32 MiB (16 instances)
      L3:                        60 MiB (1 instance)
    NUMA:                        
      NUMA node(s):              1
      NUMA node0 CPU(s):         0-31
    Vulnerabilities:             
      Gather data sampling:      Not affected
      Ghostwrite:                Not affected
      Indirect target selection: Not affected
      Itlb multihit:             Not affected
      L1tf:                      Not affected
      Mds:                       Not affected
      Meltdown:                  Not affected
      Mmio stale data:           Not affected
      Reg file data sampling:    Not affected
      Retbleed:                  Not affected
      Spec rstack overflow:      Not affected
      Spec store bypass:         Mitigation; Speculative Store Bypass disabled via prctl
      Spectre v1:                Mitigation; usercopy/swapgs barriers and __user pointer sanitization
      Spectre v2:                Mitigation; Enhanced / Automatic IBRS; IBPB conditional; PBRSB-eIBRS SW sequence; BHI BHI_DIS_S
      Srbds:                     Not affected
      Tsa:                       Not affected
      Tsx async abort:           Not affected
    ubuntu@ip-172-31-0-206:~$ 



