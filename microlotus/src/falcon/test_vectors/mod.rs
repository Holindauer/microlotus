//! Precomputed Falcon signature test vectors from `falcon_multisig.bin`.

use crate::{
    falcon::{
        params::{
            FALCON_OMEGA_2N, FALCON_OMEGA_2N_U16, FALCON_OMEGA_N, FALCON_OMEGA_N_U16, FALCON_Q,
            FALCON_RING_DEGREE, TEST_VECTOR_ROWS,
        },
        ring_ops::ntt::NttPlan,
    },
    field::falcon::Fp12289,
};

use std::sync::LazyLock;

const RAW: &[u8] = include_bytes!("falcon_multisig.bin");

struct TestVectors {
    t: Vec<u16>,
    h: Vec<u16>,
    s0: Vec<u16>,
    s1: Vec<u16>,
}

fn read_u16(buf: &[u8], off: &mut usize) -> u16 {
    let v = u16::from_le_bytes(buf[*off..*off + 2].try_into().unwrap());
    *off += 2;
    v
}

fn read_u32(buf: &[u8], off: &mut usize) -> u32 {
    let v = u32::from_le_bytes(buf[*off..*off + 4].try_into().unwrap());
    *off += 4;
    v
}

fn read_bytes(buf: &[u8], off: &mut usize, n: usize) -> Vec<u8> {
    let v = buf[*off..*off + n].to_vec();
    *off += n;
    v
}

fn read_u16_slice(buf: &[u8], off: &mut usize, n: usize) -> Vec<u16> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_u16(buf, off));
    }
    out
}

fn parse(raw: &[u8]) -> TestVectors {
    assert!(raw.len() >= 4 + 2 + 4 + 4 + 2 + 2 + 4 + 4);
    assert_eq!(&raw[..4], b"FMS1", "bad falcon_multisig.bin magic");
    let mut off = 4;

    let q = read_u16(raw, &mut off);
    let ring_degree = read_u32(raw, &mut off) as usize;
    let num_signers = read_u32(raw, &mut off) as usize;
    let omega_2n = read_u16(raw, &mut off);
    let omega_n = read_u16(raw, &mut off);
    let msg_len = read_u32(raw, &mut off) as usize;
    let salt_len = read_u32(raw, &mut off) as usize;

    assert_eq!(q, FALCON_Q);
    assert_eq!(ring_degree, FALCON_RING_DEGREE);
    assert_eq!(num_signers, TEST_VECTOR_ROWS);
    assert_eq!(omega_2n, FALCON_OMEGA_2N_U16);
    assert_eq!(omega_n, FALCON_OMEGA_N_U16);

    let _msg = read_bytes(raw, &mut off, msg_len);
    let _salt = read_bytes(raw, &mut off, salt_len);

    let t = read_u16_slice(raw, &mut off, ring_degree);
    let flat = num_signers * ring_degree;
    let h = read_u16_slice(raw, &mut off, flat);
    let s0 = read_u16_slice(raw, &mut off, flat);
    let s1 = read_u16_slice(raw, &mut off, flat);
    assert_eq!(off, raw.len(), "trailing bytes in falcon_multisig.bin");

    TestVectors { t, h, s0, s1 }
}

static TEST_VECTORS: LazyLock<TestVectors> = LazyLock::new(|| parse(RAW));

/// Raw Falcon multisignature witness over `F_p` before extension-field lifting.
pub struct FalconWitness {
    pub t: Vec<Fp12289>,
    pub h: Vec<Fp12289>,
    pub s0: Vec<Fp12289>,
    pub s1: Vec<Fp12289>,
}

fn coeffs(row: &[u16]) -> Vec<Fp12289> {
    row.iter().copied().map(Fp12289).collect()
}

fn row(table: &[u16], sigma: usize) -> &[u16] {
    let n = FALCON_RING_DEGREE;
    let src = sigma % TEST_VECTOR_ROWS;
    &table[src * n..(src + 1) * n]
}

/// Load the first `num_signatures` entries from committed Falcon test vectors.
pub fn load_from_test_vectors(num_signatures: usize) -> FalconWitness {
    assert!(
        num_signatures.is_power_of_two(),
        "num_signatures must be a power of two, got {num_signatures}"
    );

    let n = FALCON_RING_DEGREE;
    let t = coeffs(&TEST_VECTORS.t);
    let mut h = Vec::with_capacity(num_signatures * n);
    let mut s0 = Vec::with_capacity(num_signatures * n);
    let mut s1 = Vec::with_capacity(num_signatures * n);
    for sigma in 0..num_signatures {
        h.extend(coeffs(row(&TEST_VECTORS.h, sigma)));
        s0.extend(coeffs(row(&TEST_VECTORS.s0, sigma)));
        s1.extend(coeffs(row(&TEST_VECTORS.s1, sigma)));
    }

    let plan = NttPlan::new(n, FALCON_OMEGA_2N, FALCON_OMEGA_N);
    for sigma in 0..num_signatures {
        let lo = sigma * n;
        let hi = lo + n;
        let h_times_s1 = plan.mul_negacyclic(&h[lo..hi], &s1[lo..hi]);
        for j in 0..n {
            debug_assert_eq!(
                s0[lo + j] + h_times_s1[j],
                t[j],
                "Falcon check s0 + s1*h = t failed at sigma={sigma}, coeff={j}"
            );
        }
    }

    FalconWitness { t, h, s0, s1 }
}
