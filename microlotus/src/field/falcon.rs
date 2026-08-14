//! Arithmetic over the Falcon prime field, with modulus
//!
//! ```text
//! q = 12289 = 2^13 + 2^12 + 1 = 3 * 2^12 + 1.
//! ```
//!
//! This is the NTT-friendly prime used by the Falcon signature scheme
//! (Falcon-512 / Falcon-1024, rings `Z_q[X]/(X^n+1)` for `n in {512, 1024}`)
//! and by BLISS / NewHope. It is a 14-bit prime with `q - 1 = 3 * 2^12`,
//! so `Z_q` contains primitive `2n`-th roots of unity for every `n <= 2^11`,
//! which is exactly what the negacyclic NTT needs.
//!
//! This file is the `fermat.rs` analogue for `q = 12289`, but rather than a
//! direct port (which reduces with the `%` operator) it implements the fast,
//! multiplication-free / shift-based reductions used by the fastest Falcon
//! implementations in the literature, and exposes them as a menu so the caller
//! can pick the right one for a given input range.
//!
//! # Reduction menu (see the `reduction` functions below)
//!
//! | function                  | computes                  | input range         | output range        | cost |
//! |---------------------------|---------------------------|---------------------|---------------------|------|
//! | [`reduce_rem`]            | `x mod q` (exact)         | any `u32`           | `[0, q)`            | compiler-lowered Barrett (`mulhi`+shift) |
//! | [`barrett_reduce`]        | `x mod q` (exact)         | `x < 2^28`          | `[0, q)`            | 1 mul, 1 shift, 1 mul, 1 cond. sub |
//! | [`montgomery_reduce`]     | `x * 2^-16 mod q` (exact) | `x < q * 2^16`      | `[0, q)`            | 2 mul, 1 shift, 1 cond. sub |
//! | [`kred`]                  | `3*c mod q` (scaled)      | any `i32`           | `\|d\| < q + \|c\|/2^12` | 2 shift, 1 mul-by-3, 1 sub |
//! | [`kred_2x`]               | `9*c mod q` (scaled)      | any `i32`           | `\|d\| < ...`       | shifts + adds |
//! | [`barrett_reduce_signed`] | `a mod q` (centered)      | any `i32`           | `\|r\| <= q/2 = 6144` | 1 mul, 1 shift, 1 mul, 1 sub |
//!
//! "scaled" means the result is congruent to `k*c` (resp. `k^2*c`) rather than
//! `c`, where `k = 3`; the implicit factors of `k` are tracked and cancelled
//! once at the end of an NTT (Longa–Naehrig), never per multiplication.
//!
//! # Which is fastest?
//!
//! **Measured result (Apple M-series, `--release`, `benches/falcon_prime_field.rs`).**
//! The headline surprise: with this compile-time-constant modulus on a 64-bit
//! target, the plain `%` operator is the fastest, and every hand-rolled bit-shift
//! trick — including Montgomery — is slower. Per-op cost over length-1024 arrays:
//!
//! ```text
//! reduction only (reduce a precomputed product):
//!   reduce_rem (`%`)        0.48 ns   <- fastest
//!   barrett_reduce          0.74 ns
//!   montgomery_reduce       0.85 ns
//!   kred  (Longa–Naehrig)   0.96 ns   (only ≡ 3c, still scaled — not reduced)
//!   kred_2x                 1.34 ns
//!
//! full field multiply  a*b mod q  (multiply + reduce):
//!   canonical, `%`          0.60 ns   <- fastest
//!   canonical, Barrett      0.81 ns
//!   Montgomery (montymul)   1.07 ns
//!
//! multiply chain  a^(q-2)  (modular inverse, ~21 multiplies):
//!   canonical, `%`          14.4 ns   <- fastest
//!   Montgomery              51.8 ns
//! ```
//!
//! Why `%` wins: LLVM lowers `x % 12289` to an optimal Barrett `mulhi`+shift with
//! no correction step and then auto-vectorizes it; a hand Barrett carries an
//! extra conditional subtraction, `kred`'s output is wider and still scaled, and
//! Montgomery's REDC spends two multiplies plus a mask where `%` spends one
//! `mulhi`. Montgomery's usual edge — turning an expensive division into cheap
//! shifts — simply does not exist here, because `%` against a constant *already*
//! compiles to a divisionless Barrett. **You cannot beat the compiler on scalar
//! reduction with a constant modulus, even for long multiply chains.**
//!
//! The bit-shift / Montgomery / `K-RED` tricks from the Falcon literature pay off
//! in regimes this scalar field is not in: (a) explicit SIMD intrinsics (NEON
//! `sqdmulh`, AVX2), where there is no per-lane integer divide; (b) a *runtime*
//! (non-constant) modulus, where `%` becomes a true hardware division; (c)
//! microcontrollers with slow division; and (d) an NTT that *defers* reduction —
//! reducing once per multiply, letting values grow to 32 bits, and cancelling the
//! accumulated `k` factor a single time at the end (Longa–Naehrig). The Falcon
//! speedups come from that amortization and vectorization, not from a faster
//! individual scalar reduction.
//!
//! Accordingly this file ships two field types and the full primitive menu:
//!
//! * [`Fp12289`] — canonical representation (the stored `u16` *is* the residue in
//!   `[0, q)`, like [`super::fermat::Fp257`]). `Mul` uses [`reduce_rem`] (`%`).
//!   **This is the fastest option on this target and the recommended default.**
//! * [`Fp12289Mont`] — Montgomery representation (stored `u16` is `a*R mod q`,
//!   `R = 2^16`); `Mul` is one [`montymul`] with no domain conversion. Slower
//!   here, but it is the representation Falcon / HAWK use and the one that wins in
//!   SIMD / non-constant-modulus / Montgomery-domain-NTT settings, so it is
//!   provided for interoperability and porting.
//!
//! For the NTT itself, the fastest known scalar approach multiplies by *known*
//! twiddle constants with a precomputed Barrett factor (one operand known) and
//! only fully reduces every couple of levels; [`kred`] / [`kred_2x`] give the
//! multiplication-free variant. Those are NTT-internal and left to the NTT
//! module; the primitives they need live here, each documented with its range.
//!
//! # References
//! * T. Pornin, *New Efficient, Constant-Time Implementations of Falcon*,
//!   eprint 2019/893 — the reference `mq_montymul` (Montgomery, `R = 2^16`).
//! * P. Longa, M. Naehrig, *Speeding up the Number Theoretic Transform for
//!   Faster Ideal Lattice-Based Cryptography*, CANS 2016 / eprint 2016/504 —
//!   the `K-RED` / `K-RED-2x` shift-based reduction for `q = k*2^m + 1`.
//! * Becker, Hwang, Kannwischer, Yang, Yang, *Neon NTT* (TCHES 2022) and
//!   D. T. Nguyen, K. Gaj, *Fast Falcon … using ARMv8 NEON*, PQC 2022 — the
//!   signed Barrett reduction/multiplication for `q = 12289` (`v = 5461, i = 11`).

use super::field::Field;
use rand::Rng;
use std::{
    fmt::{Debug, Display},
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

/// The Falcon prime `q = 12289 = 3 * 2^12 + 1`.
pub const MODULUS: u16 = 12289;
const Q: u32 = MODULUS as u32;

// --- K-RED parameters: q = K * 2^M + 1 ---
const KRED_K: i32 = 3;
const KRED_M: u32 = 12;
const KRED_MASK: i32 = (1 << KRED_M) - 1; // 0xFFF

// --- Montgomery parameters for R = 2^16 ---
/// `-q^{-1} mod 2^16` (Falcon's `Q0I`): makes `x + m*q` a multiple of `2^16`.
const MONT_Q0I: u32 = 12287;
/// `2^16 mod q` — the Montgomery representative of `1`.
const MONT_R: u16 = 4091;
/// `2^32 mod q` — multiply by this (via `montymul`) to enter the Montgomery domain.
const MONT_R2: u16 = 10952;

// --- Unsigned Barrett parameters (exact, for inputs `< 2^28`) ---
// est = floor(x * M / 2^S) is within 1 of floor(x / q); proof: with
// M = floor(2^S/q) we have floor(x/q) - est <= floor(x*(2^S mod q)/(q*2^S) + 1),
// and for x < 2^28, S = 32 this is <= 1, so a single conditional subtraction
// fully reduces the result. Verified exhaustively over [0, 2^28) in the tests.
const BARRETT_SHIFT: u32 = 32;
const BARRETT_M: u64 = (1u64 << BARRETT_SHIFT) / Q as u64; // = 349496

// --- Signed/centered Barrett parameters ---
// t = round(a / q) computed as round(a * M / 2^S) with M = round(2^S / q).
// The NEON Falcon paper uses the 16-bit-SIMD-tuned (v = 5461, i = 11), i.e. a
// 14-bit constant valid for |a| < 2^16. On a scalar 64-bit target we are not
// limited by lane width, so we widen to S = 43 (M = round(2^43/q) = 715769633),
// which keeps the result fully centered (|r| <= q/2) over the entire i32 range
// at the same instruction cost. Verified in the tests.
const BARRETT_SIGNED_MUL: i64 = 715_769_633;
const BARRETT_SIGNED_SHIFT: u32 = 43;

// =============================================================================
// Reduction menu
// =============================================================================

/// Exact reduction `x mod q` for any `u32`, via the `%` operator.
///
/// The modulus is a compile-time constant, so the compiler lowers this to a
/// `mulhi` + shift sequence (essentially Barrett) — there is no hardware
/// division. Kept as the correctness oracle and a baseline for benchmarking.
#[inline(always)]
pub fn reduce_rem(x: u32) -> u16 {
    (x % Q) as u16
}

/// Exact reduction `x mod q` into `[0, q)` using Barrett's method with shifts.
///
/// **Valid for `x < 2^28`** — which covers a product of two reduced elements,
/// since `(q-1)^2 = 150_994_944 < 2^28`, and any 16-bit input. A single
/// conditional subtraction suffices in this range (proven in the module comment,
/// verified exhaustively in tests).
///
/// Provided as the explicit bit-shift reduction, but note it benchmarks *slower*
/// than [`reduce_rem`] here (the compiler already emits an optimal Barrett for a
/// constant modulus). It is the right tool when the modulus is *not* a
/// compile-time constant, or as a building block for vectorized code.
#[inline(always)]
pub fn barrett_reduce(x: u32) -> u16 {
    debug_assert!(
        (x as u64) < (1u64 << 28),
        "barrett_reduce: input must be < 2^28"
    );
    let est = ((x as u64 * BARRETT_M) >> BARRETT_SHIFT) as u32; // approx floor(x/q)
    let r = x - est * Q; // in [0, 2q)
    let r = r.wrapping_sub(Q); // in [-q, q) as i32-via-u32
    r.wrapping_add(Q & ((r as i32 >> 31) as u32)) as u16 // conditional + q
}

/// Montgomery reduction (REDC) for `R = 2^16`: returns `x * 2^-16 mod q` in `[0, q)`.
///
/// **Valid for `x < q * 2^16`** (`= 805_371_904`), which a product of two
/// reduced elements (`< 2^28`) satisfies with room to spare. This is the core
/// of [`montymul`] and the Falcon reference `mq_montymul` (Pornin 2019).
#[inline(always)]
pub fn montgomery_reduce(x: u32) -> u16 {
    debug_assert!(x < (Q << 16), "montgomery_reduce: input must be < q*2^16");
    let m = x.wrapping_mul(MONT_Q0I) & 0xFFFF; // (x mod 2^16) * (-q^{-1}) mod 2^16
    let t = (x + m * Q) >> 16; // (x + m*q)/2^16, exact division; t in [0, 2q)
    let t = t.wrapping_sub(Q); // in [-q, q)
    t.wrapping_add(Q & ((t as i32 >> 31) as u32)) as u16 // conditional + q
}

/// Montgomery multiply: `montymul(a, b) = a * b * 2^-16 mod q`.
///
/// With both operands in Montgomery form (`a = xR`, `b = yR`) this returns the
/// Montgomery form of `x*y` (`= xyR`) with no conversion — the fast path for
/// [`Fp12289Mont`]. Inputs must be reduced (`< q`).
#[inline(always)]
pub fn montymul(a: u16, b: u16) -> u16 {
    montgomery_reduce(a as u32 * b as u32)
}

/// Longa–Naehrig `K-RED`: returns `d ≡ 3*c (mod q)` using only shifts/adds.
///
/// Exploits `3 * 2^12 ≡ -1 (mod q)`. Accepts **any `i32`** and guarantees
/// `|d| < q + |c| / 2^12`, so one call turns a 28-bit product into a value of
/// magnitude `< 2^16`. The result carries an extra factor of `k = 3`; in an NTT
/// these factors are accumulated and cancelled once at the end (multiply by a
/// fixed `k^{-s}`), never per multiplication. Not an exact `c mod q`.
#[inline(always)]
pub fn kred(c: i32) -> i32 {
    KRED_K * (c & KRED_MASK) - (c >> KRED_M)
}

/// Longa–Naehrig `K-RED-2x`: returns `d ≡ 9*c (mod q)` (two merged `K-RED` steps).
///
/// Splits `c = c0 + c1*2^12 + c2*2^24` and returns `9*c0 - 3*c1 + c2`. Carries
/// an extra factor `k^2 = 9`. Use when a value may have grown past what a single
/// [`kred`] keeps in range.
#[inline(always)]
pub fn kred_2x(c: i32) -> i32 {
    let c0 = c & KRED_MASK;
    let c1 = (c >> KRED_M) & KRED_MASK;
    let c2 = c >> (2 * KRED_M);
    KRED_K * KRED_K * c0 - KRED_K * c1 + c2
}

/// Signed/centered Barrett reduction: returns `r ≡ a (mod q)` with `r` centered
/// around `0` (`|r| <= q/2 = 6144`).
///
/// **Valid for any `i32`** (verified exhaustively near `0` and across the range
/// in tests). This is the scalar analogue of the 3-instruction NEON `barrett_mod`
/// used in NTTs that keep coefficients centered around `0` to exploit signed
/// multiply-high instructions; see the constant definition above for the choice
/// of `M`/`S` versus the SIMD-tuned `v = 5461, i = 11`.
#[inline(always)]
pub fn barrett_reduce_signed(a: i32) -> i32 {
    let t =
        (a as i64 * BARRETT_SIGNED_MUL + (1 << (BARRETT_SIGNED_SHIFT - 1))) >> BARRETT_SIGNED_SHIFT; // round(a/q)
    // t*q can exceed i32 near the extremes, so finish in i64; |r| <= q/2 fits i32.
    (a as i64 - t * MODULUS as i64) as i32
}

// =============================================================================
// Fp12289 — canonical representation (drop-in analogue of fermat::Fp257)
// =============================================================================

/// Element of `F_q` for `q = 12289`, stored as its canonical residue in `[0, q)`.
///
/// Arithmetic returns literal residues (like [`super::fermat::Fp257`]). `Mul`
/// reduces with [`reduce_rem`] (`%`), which the compiler lowers to an optimal
/// Barrett sequence and which benchmarks fastest among the exact scalar
/// reductions here (see the module-level note).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize)]
pub struct Fp12289(pub u16);

impl Field for Fp12289 {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const N_BYTES: usize = 2;

    fn is_zero(&self) -> bool {
        self.0 == 0
    }

    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");
        // a^{-1} = a^{q-2} by Fermat's little theorem.
        self.power(Q - 2)
    }

    fn random(rng: &mut impl Rng) -> Self {
        Self(rng.random_range(0..MODULUS))
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let mut buf = [0u8; 2];
        buf.copy_from_slice(bytes);
        Self(barrett_reduce(u16::from_le_bytes(buf) as u32))
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.0.to_le_bytes().to_vec()
    }
}

impl Add for Fp12289 {
    type Output = Self;
    #[inline(always)]
    fn add(self, other: Self) -> Self::Output {
        // both < q < 2^14, so the sum < 2q < 2^15 fits in u16.
        let sum = self.0 + other.0;
        if sum >= MODULUS {
            Self(sum - MODULUS)
        } else {
            Self(sum)
        }
    }
}

impl Sub for Fp12289 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, other: Self) -> Self::Output {
        if self.0 >= other.0 {
            Self(self.0 - other.0)
        } else {
            Self(self.0 + MODULUS - other.0)
        }
    }
}

impl Mul for Fp12289 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, other: Self) -> Self::Output {
        // The modulus is a compile-time constant, so `%` is lowered to an
        // optimal Barrett (mulhi + shift) sequence — empirically the fastest
        // exact scalar reduction here, beating the hand-rolled `barrett_reduce`
        // (see benches/falcon_prime_field.rs). The product is < (q-1)^2 < 2^28.
        Self(reduce_rem(self.0 as u32 * other.0 as u32))
    }
}

impl Neg for Fp12289 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self::Output {
        if self.0 == 0 {
            Self(0)
        } else {
            Self(MODULUS - self.0)
        }
    }
}

impl AddAssign for Fp12289 {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl SubAssign for Fp12289 {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl MulAssign for Fp12289 {
    fn mul_assign(&mut self, other: Self) {
        *self = *self * other;
    }
}

impl From<u8> for Fp12289 {
    fn from(value: u8) -> Self {
        Self(value as u16)
    }
}

impl Display for Fp12289 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

// =============================================================================
// Fp12289Mont — Montgomery representation (fast multiply, NTT/exponentiation)
// =============================================================================

/// Element of `F_q` for `q = 12289` in Montgomery form: the stored `u16` is
/// `a * R mod q` with `R = 2^16`.
///
/// `Add`/`Sub`/`Neg` are identical to the canonical field (Montgomery form is
/// linear), and `Mul` is a single [`montymul`] with no domain conversion. This is
/// the representation Falcon / HAWK use; on a 64-bit target with a constant
/// modulus it benchmarks *slower* than the canonical [`Fp12289`] (see the
/// module-level note), so it is provided for interoperability and for the
/// SIMD / non-constant-modulus / Montgomery-domain-NTT settings where it wins.
/// `Display`, `to_bytes`, and equality observe the canonical value, so this type
/// is interchangeable with [`Fp12289`] at the API boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fp12289Mont(pub u16);

impl Fp12289Mont {
    /// Enter the Montgomery domain from a canonical residue in `[0, q)`.
    #[inline(always)]
    pub fn from_canonical(v: u16) -> Self {
        debug_assert!(v < MODULUS);
        // v * R2 * R^{-1} = v * R (mod q).
        Self(montymul(v, MONT_R2))
    }

    /// Leave the Montgomery domain, returning the canonical residue in `[0, q)`.
    #[inline(always)]
    pub fn to_canonical(self) -> u16 {
        // (a*R) * R^{-1} = a (mod q).
        montgomery_reduce(self.0 as u32)
    }
}

impl Field for Fp12289Mont {
    const ZERO: Self = Self(0);
    /// Montgomery form of `1` is `R mod q = 4091`.
    const ONE: Self = Self(MONT_R);
    const N_BYTES: usize = 2;

    fn is_zero(&self) -> bool {
        // 0 is the unique element whose Montgomery form is 0.
        self.0 == 0
    }

    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");
        // power() stays in the Montgomery domain (ONE = R, Mul = montymul),
        // so a^{q-2} yields the Montgomery form of a^{-1}.
        self.power(Q - 2)
    }

    fn random(rng: &mut impl Rng) -> Self {
        Self::from_canonical(rng.random_range(0..MODULUS))
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let mut buf = [0u8; 2];
        buf.copy_from_slice(bytes);
        Self::from_canonical(barrett_reduce(u16::from_le_bytes(buf) as u32))
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.to_canonical().to_le_bytes().to_vec()
    }
}

impl Add for Fp12289Mont {
    type Output = Self;
    #[inline(always)]
    fn add(self, other: Self) -> Self::Output {
        let sum = self.0 + other.0;
        if sum >= MODULUS {
            Self(sum - MODULUS)
        } else {
            Self(sum)
        }
    }
}

impl Sub for Fp12289Mont {
    type Output = Self;
    #[inline(always)]
    fn sub(self, other: Self) -> Self::Output {
        if self.0 >= other.0 {
            Self(self.0 - other.0)
        } else {
            Self(self.0 + MODULUS - other.0)
        }
    }
}

impl Mul for Fp12289Mont {
    type Output = Self;
    #[inline(always)]
    fn mul(self, other: Self) -> Self::Output {
        // (xR)(yR)R^{-1} = (xy)R: stays in the Montgomery domain, no conversion.
        Self(montymul(self.0, other.0))
    }
}

impl Neg for Fp12289Mont {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self::Output {
        if self.0 == 0 {
            Self(0)
        } else {
            Self(MODULUS - self.0)
        }
    }
}

impl AddAssign for Fp12289Mont {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl SubAssign for Fp12289Mont {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl MulAssign for Fp12289Mont {
    fn mul_assign(&mut self, other: Self) {
        *self = *self * other;
    }
}

impl From<u8> for Fp12289Mont {
    fn from(value: u8) -> Self {
        Self::from_canonical(value as u16)
    }
}

impl Display for Fp12289Mont {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.to_canonical())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;

    field_unit_tests!(
        mod falcon_prime_12289_field_unit,
        F = crate::field::falcon::Fp12289,
        n_bytes = 2
    );

    field_unit_tests!(
        mod falcon_prime_12289_montgomery_field_unit,
        F = crate::field::falcon::Fp12289Mont,
        n_bytes = 2
    );

    /// Exhaustively check that `barrett_reduce` equals `x % q` over its entire
    /// declared input range `[0, 2^28)` (the product range), with the single
    /// conditional subtraction sufficing.
    #[test]
    fn barrett_reduce_exhaustive() {
        for x in 0..(1u32 << 28) {
            assert_eq!(barrett_reduce(x), (x % Q) as u16, "x = {x}");
        }
    }

    /// Exhaustively check `montgomery_reduce` over the product range: it must
    /// equal `x * R^{-1} mod q`.
    #[test]
    fn montgomery_reduce_exhaustive() {
        let r_inv = {
            // R^{-1} mod q via Fermat (R = 2^16).
            let mut acc = 1u64;
            let mut base = (1u64 << 16) % Q as u64;
            let mut e = Q as u64 - 2;
            while e > 0 {
                if e & 1 == 1 {
                    acc = acc * base % Q as u64;
                }
                base = base * base % Q as u64;
                e >>= 1;
            }
            acc
        };
        for x in 0..(1u32 << 28) {
            let expect = (x as u64 * r_inv % Q as u64) as u16;
            assert_eq!(montgomery_reduce(x), expect, "x = {x}");
        }
    }

    /// `kred(c) ≡ 3c (mod q)` and `kred_2x(c) ≡ 9c (mod q)` for all reduced-product
    /// inputs and a band of negatives; also that one `kred` keeps a 28-bit
    /// product in magnitude `< 2^16`.
    #[test]
    fn kred_congruences_and_bounds() {
        let check = |c: i32| {
            let m = Q as i32;
            assert_eq!(kred(c).rem_euclid(m), (3 * (c.rem_euclid(m))).rem_euclid(m));
            assert_eq!(
                kred_2x(c).rem_euclid(m),
                (9 * (c.rem_euclid(m))).rem_euclid(m)
            );
        };
        for c in 0..(1i32 << 24) {
            check(c);
            assert!(kred(c).unsigned_abs() < (1 << 16) || c >= (1 << 24));
        }
        for c in -(1i32 << 22)..0 {
            check(c);
        }
        // Full 28-bit products: one kred lands in magnitude < 2^16.
        for &c in &[(MODULUS as i32 - 1).pow(2), (1 << 28) - 1, 0, 1, 4096, 4097] {
            assert!(kred(c).unsigned_abs() < (1 << 16), "c = {c}");
        }
    }

    /// `barrett_reduce_signed(a) ≡ a (mod q)` and stays centered (`|r| <= q/2`)
    /// for every `i32`: exhaustive in a dense band around `0`, strided elsewhere,
    /// plus the extremes.
    #[test]
    fn barrett_signed_congruence_and_bound() {
        let m = Q as i32;
        let mut max_abs = 0u32;
        let mut record = |a: i32| {
            let r = barrett_reduce_signed(a);
            assert_eq!(r.rem_euclid(m), a.rem_euclid(m), "a = {a}");
            max_abs = max_abs.max(r.unsigned_abs());
        };
        for a in -(1i32 << 20)..(1i32 << 20) {
            record(a);
        }
        let mut a = i32::MIN as i64;
        while a <= i32::MAX as i64 {
            record(a as i32);
            a += 100_003; // prime stride across the whole range
        }
        for &a in &[i32::MIN, i32::MIN + 1, i32::MAX - 1, i32::MAX] {
            record(a);
        }
        assert!(max_abs <= 6144, "centered bound exceeded: {max_abs}");
    }

    /// The two field representations agree on every operation.
    #[test]
    fn canonical_and_montgomery_agree() {
        use rand::{SeedableRng, rngs::StdRng};
        let mut rng = StdRng::seed_from_u64(7);
        for _ in 0..100_000 {
            let x = rng.random_range(0..MODULUS);
            let y = rng.random_range(0..MODULUS);
            let (a, b) = (Fp12289(x), Fp12289(y));
            let (am, bm) = (
                Fp12289Mont::from_canonical(x),
                Fp12289Mont::from_canonical(y),
            );

            assert_eq!((a + b).0, (am + bm).to_canonical());
            assert_eq!((a - b).0, (am - bm).to_canonical());
            assert_eq!((a * b).0, (am * bm).to_canonical());
            assert_eq!((-a).0, (-am).to_canonical());
            if x != 0 {
                assert_eq!(a.invert().0, am.invert().to_canonical());
            }
        }
    }

    /// `Mul` matches the naive `%`-based reference on random inputs.
    #[test]
    fn mul_matches_reference() {
        use rand::{SeedableRng, rngs::StdRng};
        let mut rng = StdRng::seed_from_u64(1);
        for _ in 0..1_000_000 {
            let x = rng.random_range(0..MODULUS);
            let y = rng.random_range(0..MODULUS);
            let expect = (x as u32 * y as u32 % Q) as u16;
            assert_eq!((Fp12289(x) * Fp12289(y)).0, expect);
        }
    }
}
