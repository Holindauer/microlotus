//! Precomputed Falcon signature test vectors from `falcon_multisig.bin`.

use std::sync::LazyLock;

use crate::falcon::constants::{
    FALCON_OMEGA_2N_U16, FALCON_OMEGA_N_U16, FALCON_Q, FALCON_RING_DEGREE, MAX_NUM_SIGNATURES,
};

const RAW: &[u8] = include_bytes!("falcon_multisig.bin");

struct TestVectors {
    message: Vec<u8>,
    salt: Vec<u8>,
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
    assert_eq!(num_signers, MAX_NUM_SIGNATURES);
    assert_eq!(omega_2n, FALCON_OMEGA_2N_U16);
    assert_eq!(omega_n, FALCON_OMEGA_N_U16);

    let message = read_bytes(raw, &mut off, msg_len);
    let salt = read_bytes(raw, &mut off, salt_len);
    let t = read_u16_slice(raw, &mut off, ring_degree);
    let flat = num_signers * ring_degree;
    let h = read_u16_slice(raw, &mut off, flat);
    let s0 = read_u16_slice(raw, &mut off, flat);
    let s1 = read_u16_slice(raw, &mut off, flat);
    assert_eq!(off, raw.len(), "trailing bytes in falcon_multisig.bin");

    TestVectors {
        message,
        salt,
        t,
        h,
        s0,
        s1,
    }
}

static TEST_VECTORS: LazyLock<TestVectors> = LazyLock::new(|| parse(RAW));

pub fn message() -> &'static [u8] {
    &TEST_VECTORS.message
}

pub fn salt() -> &'static [u8] {
    &TEST_VECTORS.salt
}

pub fn t() -> &'static [u16] {
    &TEST_VECTORS.t
}

pub fn h_row(sigma: usize) -> &'static [u16] {
    let n = FALCON_RING_DEGREE;
    &TEST_VECTORS.h[sigma * n..(sigma + 1) * n]
}

pub fn s0_row(sigma: usize) -> &'static [u16] {
    let n = FALCON_RING_DEGREE;
    &TEST_VECTORS.s0[sigma * n..(sigma + 1) * n]
}

pub fn s1_row(sigma: usize) -> &'static [u16] {
    let n = FALCON_RING_DEGREE;
    &TEST_VECTORS.s1[sigma * n..(sigma + 1) * n]
}
