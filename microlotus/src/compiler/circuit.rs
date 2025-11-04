use crate::{field::{extension_field::ExtensionField, field::Field}, compiler::gate::{Gate, Op}};
use rand::{rngs::StdRng, SeedableRng};
use std::marker::PhantomData;

/// QAP arithmetic circuit arithmetized over the subfield F.
/// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x) )
#[derive(Debug, Clone)]
#[allow(non_snake_case)]
pub struct Circuit<F: Field, K: ExtensionField<F> + Field> {
    pub z: Vec<F>,
    pub A: Vec<Vec<F>>,
    pub B: Vec<Vec<F>>,
    pub C: Vec<Vec<F>>,
    pub q_m: Vec<F>,
    pub gates: Vec<Gate<F>>,
    pub raw_addresses_A: Vec<usize>,
    pub raw_addresses_B: Vec<usize>,
    pub raw_addresses_C: Vec<usize>,
    _phantom: PhantomData<K>,
}

impl<F: Field, K: ExtensionField<F> + Field> Circuit<F, K> {
    #[allow(non_snake_case)]
    pub fn new(gates: Vec<Gate<F>>) -> Self {
        assert!(!gates.is_empty(), "gates must be non-empty");
        assert!(gates.len().is_power_of_two());

        match gates[0].op {
            Op::IO => {
                let v = gates[0].value.expect("first IO gate must have a value");
                assert!(v == F::ONE, "first gate must be IO(1) to supply the ONE wire");
            }
            _ => panic!("first gate must be IO(1) to supply the ONE wire"),
        }
        let one_idx = 0usize;

        let m = gates.len();
        let n = m; 

        let mut A = vec![vec![F::ZERO; n]; m];
        let mut B = vec![vec![F::ZERO; n]; m];
        let mut C = vec![vec![F::ZERO; n]; m];
        let mut q_m = vec![F::ZERO; m];

        let mut raw_addresses_A = vec![];
        let mut raw_addresses_B = vec![];
        let mut raw_addresses_C = vec![];

        let mut z: Vec<F> = Vec::with_capacity(n);

        // Evaluate rows in order; inputs must be prior outputs
        for (i, g) in gates.iter().enumerate() {
            match g.op {
                Op::IO => {
                    let val = g.value.expect("IO gate must carry a value");

                    // symbolic read of constant 
                    q_m[i] = F::ONE;
                    A[i][i] = F::ONE;
                    B[i][one_idx] = F::ONE;
                    C[i][i] = F::ONE;
                    z.push(val);

                    // raw addresses
                    raw_addresses_A.push(i);
                    raw_addresses_B.push(one_idx);
                    raw_addresses_C.push(i);
                }
                Op::Add => {
                    let l = g.left_address.expect("Add gate missing left_address");
                    let r = g.right_address.expect("Add gate missing right_address");

                    assert!(l < z.len() && r < z.len(), "Add inputs must be prior outputs");

                    // (1 - 0) * (z[l] + z[r] - z[i]]) == 0
                    q_m[i] = F::ZERO;
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;
                    
                    raw_addresses_A.push(l);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(i);

                    z.push(z[l] + z[r]);
                }
                Op::Sub => {
                    let l = g.left_address.expect("Sub gate missing left_address");
                    let r = g.right_address.expect("Sub gate missing right_address");
                    assert!(l < z.len() && r < z.len(), "Sub inputs must be prior outputs");
                
                    // z[i] + z[r] - z[l] = 0  =>  z[i] = z[l] - z[r]
                    // This wiring enforces subtraction by checking that the difference plus the 
                    // subtrahend is equal to the minuend.
                    q_m[i] = F::ZERO;
                    A[i][i] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][l] = F::ONE; 
                
                    raw_addresses_A.push(i);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(l);
                
                    z.push(z[l] - z[r]);
                }
                Op::Mul => {
                    let l = g.left_address.expect("Mul gate missing left_address");
                    let r = g.right_address.expect("Mul gate missing right_address");

                    assert!(l < z.len() && r < z.len(), "Mul inputs must be prior outputs");

                    q_m[i]  = F::ONE;
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;

                    raw_addresses_A.push(l);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(i);

                    z.push(z[l] * z[r]);
                },
                Op::Assert => {
                    let source_address = g.left_address.expect("Output gate missing left_address");
                    let value = g.value.expect("Output gate missing value");
                    assert!(source_address < z.len(), "Assert source address must be prior output");

                    // Assert gate is a symbolic assertion that the value at an address is equivalent 
                    //to a provided value. It does this by checking that q_m * (z[source_address] * 1 - value) == 0
                    // the value is pushed to the witness as a constant. This way the C matrix is able to access 
                    // the value as the supposed output value. The A, B, q_m matrices are wired as a multiplication
                    // of the source address w/ 1. This way, if the value multiplied by 1 is not equal to the provided 
                    // value, the constraint will fail
                    // A potential optimization here is to provide the ability to reference a past value in the 
                    // witness for the assert, rather than appending a new constant.
                    q_m[i] = F::ONE;
                    A[i][source_address] = F::ONE;
                    B[i][one_idx] = F::ONE;
                    C[i][i] = F::ONE;

                    raw_addresses_A.push(source_address);
                    raw_addresses_B.push(one_idx);
                    raw_addresses_C.push(i);

                    z.push(value);
                }
            }
        }

        assert_eq!(z.len(), n, "z length must equal number of gates");

        Self { z, A, B, C, q_m, gates, raw_addresses_A, raw_addresses_B, raw_addresses_C, _phantom: PhantomData }
    }
}

#[allow(non_snake_case)]
pub fn circuit_satisfiability_check<F: Field>(
    A: &Vec<Vec<F>>,
    B: &Vec<Vec<F>>,
    C: &Vec<Vec<F>>,
    z: &Vec<F>,
    q_m: &Vec<F>,
) -> bool {
    let m = A.len();
    let n = z.len();
    for i in 0..m {
        let (mut az, mut bz, mut cz) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..n {
            az += A[i][j] * z[j];
            bz += B[i][j] * z[j];
            cz += C[i][j] * z[j];
        }
        let out = (F::ONE - q_m[i]) * (az + bz - cz) + q_m[i] * (az * bz - cz);
        if out != F::ZERO { return false; }
    }
    true
}

pub fn example_circuit_log_k_4<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut rng = StdRng::seed_from_u64(0);

    let g0 = F::ONE;
    let g1 = F::random(&mut rng);
    let g2 = F::random(&mut rng);
    let g3 = F::random(&mut rng);
    let g4 = g1 - g2;
    let g5 = g3 * g0;
    let g6 = g4 + g5;
    let g7 = g6 + g1;
    let g8 = g7 * g2;
    let g9 = g8 + g1;
    let g10 = g9 * g0;
    let g11 = g10 + g3;
    let g12 = g11 * g4;
    let g13 = g12 + g1;
    let g14 = g13 * g0;

    // note: first IO gate must be fixed at 1 to enable symbolic execution of constant gates
    let gates: Vec<Gate<F>> = vec![
        Gate::<F>::io(g0),   // g0
        Gate::<F>::io(g1),   // g1
        Gate::<F>::io(g2),   // g2
        Gate::<F>::io(g3),   // g3
        Gate::<F>::sub(1, 2),   // g4
        Gate::<F>::mul(3, 0),   // g5
        Gate::<F>::add(4, 5),   // g6
        Gate::<F>::add(6, 1),   // g7
        Gate::<F>::mul(7, 2),   // g8
        Gate::<F>::add(8, 1),   // g9
        Gate::<F>::mul(9, 0),   // g10
        Gate::<F>::add(10, 3),  // g11
        Gate::<F>::mul(11, 4),  // g12
        Gate::<F>::add(12, 1),  // g13
        Gate::<F>::mul(13, 0),  // g14
        Gate::<F>::assert(14, g14), // g15
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.z.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k_8<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut rng = StdRng::seed_from_u64(0);

    let g0 = F::ONE;
    let g1 = F::random(&mut rng);
    let g2 = F::random(&mut rng);
    let g3 = F::random(&mut rng);
    let g4 = g1 - g2;
    let g5 = g3 * g0;
    let g6 = g4 + g5;
    let g7 = g6 + g1;
    let g8 = g7 * g2;
    let g9 = g8 + g1;
    let g10 = g9 * g0;
    let g11 = g10 + g3;
    let g12 = g11 * g4;
    let g13 = g12 + g1;
    let g14 = g13 * g0;

    let g15 = g14 + g14;
    let g16 = g15 + g15;
    let g17 = g16 + g16;
    let g18 = g17 + g17;
    let g19 = g18 + g18;
    let g20 = g19 + g19;
    let g21 = g20 + g20;
    let g22 = g21 + g21;
    let g23 = g22 + g22;
    let g24 = g23 + g23;
    let g25 = g24 + g24;
    let g26 = g25 + g25;
    let g27 = g26 + g26;
    let g28 = g27 + g27;
    let g29 = g28 + g28;
    let g30 = g29 + g29;

    let g31 = g30 + g30;
    let g32 = g31 + g31;
    let g33 = g32 + g32;
    let g34 = g33 + g33;
    let g35 = g34 + g34;
    let g36 = g35 + g35;
    let g37 = g36 + g36;
    let g38 = g37 + g37;
    let g39 = g38 + g38;
    let g40 = g39 + g39;
    let g41 = g40 + g40;
    let g42 = g41 + g41;
    let g43 = g42 + g42;
    let g44 = g43 + g43;
    let g45 = g44 + g44;
    let g46 = g45 + g45;
    let g47 = g46 + g46;
    let g48 = g47 + g47;
    let g49 = g48 + g48;
    let g50 = g49 + g49;
    let g51 = g50 + g50;
    let g52 = g51 + g51;
    let g53 = g52 + g52;
    let g54 = g53 + g53;
    let g55 = g54 + g54;
    let g56 = g55 + g55;
    let g57 = g56 + g56;
    let g58 = g57 + g57;
    let g59 = g58 + g58;
    let g60 = g59 + g59;
    let g61 = g60 + g60;
    let g62 = g61 + g61;
    let g63 = g62 + g62;
    let g64 = g63 + g63;

    // to g128
    let g65 = g64 + g64;
    let g66 = g65 + g65;
    let g67 = g66 + g66;
    let g68 = g67 + g67;
    let g69 = g68 + g68;
    let g70 = g69 + g69;
    let g71 = g70 + g70;
    let g72 = g71 + g71;
    let g73 = g72 + g72;
    let g74 = g73 + g73;
    let g75 = g74 + g74;
    let g76 = g75 + g75;
    let g77 = g76 + g76;
    let g78 = g77 + g77;
    let g79 = g78 + g78;
    let g80 = g79 + g79;
    let g81 = g80 + g80;
    let g82 = g81 + g81;
    let g83 = g82 + g82;
    let g84 = g83 + g83;
    let g85 = g84 + g84;
    let g86 = g85 + g85;
    let g87 = g86 + g86; 
    let g88 = g87 + g87;
    let g89 = g88 + g88;
    let g90 = g89 + g89;
    let g91 = g90 + g90;
    let g92 = g91 + g91;
    let g93 = g92 + g92;
    let g94 = g93 + g93;
    let g95 = g94 + g94;
    let g96 = g95 + g95;
    let g97 = g96 + g96;
    let g98 = g97 + g97;
    let g99 = g98 + g98;
    let g100 = g99 + g99;
    let g101 = g100 + g100;
    let g102 = g101 + g101;
    let g103 = g102 + g102;
    let g104 = g103 + g103;
    let g105 = g104 + g104;
    let g106 = g105 + g105;
    let g107 = g106 + g106;
    let g108 = g107 + g107;
    let g109 = g108 + g108;
    let g110 = g109 + g109;
    let g111 = g110 + g110;
    let g112 = g111 + g111;
    let g113 = g112 + g112;
    let g114 = g113 + g113;
    let g115 = g114 + g114;
    let g116 = g115 + g115;
    let g117 = g116 + g116;
    let g118 = g117 + g117;
    let g119 = g118 + g118;
    let g120 = g119 + g119;
    let g121 = g120 + g120;
    let g122 = g121 + g121;
    let g123 = g122 + g122;
    let g124 = g123 + g123;
    let g125 = g124 + g124;
    let g126 = g125 + g125;

    // note: first IO gate must be fixed at 1 to enable symbolic execution of constant gates
    let gates: Vec<Gate<F>> = vec![
        Gate::<F>::io(g0),   // g0
        Gate::<F>::io(g1),   // g1
        Gate::<F>::io(g2),   // g2
        Gate::<F>::io(g3),   // g3
        Gate::<F>::sub(1, 2),   // g4
        Gate::<F>::mul(3, 0),   // g5
        Gate::<F>::add(4, 5),   // g6
        Gate::<F>::add(6, 1),   // g7
        Gate::<F>::mul(7, 2),   // g8
        Gate::<F>::add(8, 1),   // g9
        Gate::<F>::mul(9, 0),   // g10
        Gate::<F>::add(10, 3),  // g11
        Gate::<F>::mul(11, 4),  // g12
        Gate::<F>::add(12, 1),  // g13
        Gate::<F>::mul(13, 0),  // g14
        Gate::<F>::add(14, 14), // g15
        Gate::<F>::add(15, 15), // g16
        Gate::<F>::add(16, 16), // g17
        Gate::<F>::add(17, 17), // g18
        Gate::<F>::add(18, 18), // g19
        Gate::<F>::add(19, 19), // g20
        Gate::<F>::add(20, 20), // g21
        Gate::<F>::add(21, 21), // g22
        Gate::<F>::add(22, 22), // g23
        Gate::<F>::add(23, 23), // g24
        Gate::<F>::add(24, 24), // g25
        Gate::<F>::add(25, 25), // g26
        Gate::<F>::add(26, 26), // g27
        Gate::<F>::add(27, 27), // g28
        Gate::<F>::add(28, 28), // g29
        Gate::<F>::add(29, 29), // g30
        Gate::<F>::add(30, 30), // g31
        Gate::<F>::add(31, 31), // g32
        Gate::<F>::add(32, 32), // g33
        Gate::<F>::add(33, 33), // g34
        Gate::<F>::add(34, 34), // g35
        Gate::<F>::add(35, 35), // g36
        Gate::<F>::add(36, 36), // g37
        Gate::<F>::add(37, 37), // g38
        Gate::<F>::add(38, 38), // g39
        Gate::<F>::add(39, 39), // g40
        Gate::<F>::add(40, 40), // g41
        Gate::<F>::add(41, 41), // g42
        Gate::<F>::add(42, 42), // g43
        Gate::<F>::add(43, 43), // g44
        Gate::<F>::add(44, 44), // g45
        Gate::<F>::add(45, 45), // g46
        Gate::<F>::add(46, 46), // g47
        Gate::<F>::add(47, 47), // g48
        Gate::<F>::add(48, 48), // g49
        Gate::<F>::add(49, 49), // g50
        Gate::<F>::add(50, 50), // g51
        Gate::<F>::add(51, 51), // g52
        Gate::<F>::add(52, 52), // g53
        Gate::<F>::add(53, 53), // g54
        Gate::<F>::add(54, 54), // g55
        Gate::<F>::add(55, 55), // g56
        Gate::<F>::add(56, 56), // g57
        Gate::<F>::add(57, 57), // g58
        Gate::<F>::add(58, 58), // g59
        Gate::<F>::add(59, 59), // g60
        Gate::<F>::add(60, 60), // g61
        Gate::<F>::add(61, 61), // g62
        Gate::<F>::add(62, 62), // g63
        Gate::<F>::add(63, 63), // g64
        Gate::<F>::add(64, 64), // g65
        Gate::<F>::add(65, 65), // g66
        Gate::<F>::add(66, 66), // g67
        Gate::<F>::add(67, 67), // g68
        Gate::<F>::add(68, 68), // g69
        Gate::<F>::add(69, 69), // g70
        Gate::<F>::add(70, 70), // g71
        Gate::<F>::add(71, 71), // g72
        Gate::<F>::add(72, 72), // g73
        Gate::<F>::add(73, 73), // g74
        Gate::<F>::add(74, 74), // g75
        Gate::<F>::add(75, 75), // g76
        Gate::<F>::add(76, 76), // g77
        Gate::<F>::add(77, 77), // g78
        Gate::<F>::add(78, 78), // g79
        Gate::<F>::add(79, 79), // g80
        Gate::<F>::add(80, 80), // g81
        Gate::<F>::add(81, 81), // g82
        Gate::<F>::add(82, 82), // g83
        Gate::<F>::add(83, 83), // g84
        Gate::<F>::add(84, 84), // g85
        Gate::<F>::add(85, 85), // g86
        Gate::<F>::add(86, 86), // g87
        Gate::<F>::add(87, 87), // g88
        Gate::<F>::add(88, 88), // g89
        Gate::<F>::add(89, 89), // g90
        Gate::<F>::add(90, 90), // g91
        Gate::<F>::add(91, 91), // g92
        Gate::<F>::add(92, 92), // g93
        Gate::<F>::add(93, 93), // g94
        Gate::<F>::add(94, 94), // g95
        Gate::<F>::add(95, 95), // g96
        Gate::<F>::add(96, 96), // g97
        Gate::<F>::add(97, 97), // g98
        Gate::<F>::add(98, 98), // g99
        Gate::<F>::add(99, 99), // g100
        Gate::<F>::add(100, 100), // g101
        Gate::<F>::add(101, 101), // g102
        Gate::<F>::add(102, 102), // g103
        Gate::<F>::add(103, 103), // g104
        Gate::<F>::add(104, 104), // g105
        Gate::<F>::add(105, 105), // g106
        Gate::<F>::add(106, 106), // g107
        Gate::<F>::add(107, 107), // g108
        Gate::<F>::add(108, 108), // g109
        Gate::<F>::add(109, 109), // g110
        Gate::<F>::add(110, 110), // g111
        Gate::<F>::add(111, 111), // g112
        Gate::<F>::add(112, 112), // g113
        Gate::<F>::add(113, 113), // g114
        Gate::<F>::add(114, 114), // g115
        Gate::<F>::add(115, 115), // g116
        Gate::<F>::add(116, 116), // g117
        Gate::<F>::add(117, 117), // g118
        Gate::<F>::add(118, 118), // g119
        Gate::<F>::add(119, 119), // g120
        Gate::<F>::add(120, 120), // g121
        Gate::<F>::add(121, 121), // g122
        Gate::<F>::add(122, 122), // g123
        Gate::<F>::add(123, 123), // g124
        Gate::<F>::add(124, 124), // g125
        Gate::<F>::add(125, 125), // g126
        Gate::<F>::assert(126, g126), // g127
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.z.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k_4_valid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let c = example_circuit_log_k_4::<F, K>();
    assert!(circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

pub fn example_circuit_log_k_4_invalid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut c = example_circuit_log_k_4::<F, K>();
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

pub fn example_circuit_log_k_8_valid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let c = example_circuit_log_k_8::<F, K>();
    assert!(circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}
pub fn example_circuit_log_k_8_invalid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut c = example_circuit_log_k_8::<F, K>();
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower};

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    #[test]
    fn test_example_circuit_log_k_4_valid() {
        let _ = example_circuit_log_k_4_valid::<F, K>();
    }

    #[test]
    fn test_example_circuit_log_k_4_invalid() {
        let _ = example_circuit_log_k_4_invalid::<F, K>();
    }

    #[test]
    fn test_example_circuit_log_k_8_valid() {
        let _ = example_circuit_log_k_8_valid::<F, K>();
    }

    #[test]
    fn test_example_circuit_log_k_8_invalid() {
        let _ = example_circuit_log_k_8_invalid::<F, K>();
    }

    #[test]
    fn test_all_rows_one_hot() {
        let c = example_circuit_log_k_4::<F, K>();
        for i in 0..c.A.len() {
            let cnt = |row: &Vec<F>| row.iter().filter(|&&x| x == F::ONE).count();
            assert_eq!(cnt(&c.A[i]), 1);
            assert_eq!(cnt(&c.B[i]), 1);
            assert_eq!(cnt(&c.C[i]), 1);
        }
    }

    #[test]
    fn test_circuit_false_asserts_fail() {
        let circuit = Circuit::<F, K>::new( vec![
            Gate::<F>::io(F::ONE),   
            Gate::<F>::add(0, 0), 
            Gate::<F>::mul(1, 1),
            Gate::<F>::assert(2, F::ONE),
        ]);

        assert!(!circuit_satisfiability_check(&circuit.A, &circuit.B, &circuit.C, &circuit.z, &circuit.q_m));
    }
}
