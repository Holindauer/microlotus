use crate::field::field::Field;
use core::convert::TryInto;

/// Macro for karatsuba multiplication/inversion for tower level N.  A macro is used
/// to inline a stack based karatsuba without explicitly defining each layer.
macro_rules! karatsuba_level {
    (
        N = $N:literal,
        H = $H:tt,
        prev  = { multiply: $multiply_recursive:ident, invert: $invert_recursive:ident },
        names = { multiply: $multiply_current:ident,  invert: $invert_current:ident }
    ) => {

        // Karatsuba multiplication:
        //
        // z0=x0 * y0;
        // z2=x1 * y1;
        // z3=(x0 + x1) * (y0 + y1);
        // z1= z3 -z2-z0
        //
        // (out_low, out_high) = out.split_at_mut(H);
        // out_low = z0 + 2 * z2
        // out_high = z1 + τ * (2 * z2), where τ is the previous tower generator
        #[inline(always)]
        pub fn $multiply_current<SF: Field>(out: &mut [SF; $N], a: &[SF; $N], b: &[SF; $N]) {

            // split both a and b into two halves
            let (x0s, x1s) = a.split_at($H);
            let (y0s, y1s) = b.split_at($H);
            let x0: &[SF; $H] = x0s.try_into().unwrap();
            let x1: &[SF; $H] = x1s.try_into().unwrap();
            let y0: &[SF; $H] = y0s.try_into().unwrap();
            let y1: &[SF; $H] = y1s.try_into().unwrap();

            // mutably split out into two halves at H
            let (out_low_s, out_high_s) = out.split_at_mut($H);
            let out_low:  &mut [SF; $H] = out_low_s.try_into().unwrap();
            let out_high: &mut [SF; $H] = out_high_s.try_into().unwrap();


            let (mut z0, mut z2, mut z3) =
                ([SF::ZERO; $H], [SF::ZERO; $H], [SF::ZERO; $H]);

            // z0 = x0 * y0
            // z2 = x1 * y1
            // by recursive call to karatsuba mul at lower level
            $multiply_recursive::<SF>(&mut z0, x0, y0);
            $multiply_recursive::<SF>(&mut z2, x1, y1);
            let (mut x0_plus_x1, mut y0_plus_y1) = ([SF::ZERO; $H], [SF::ZERO; $H]);
            for i in 0..$H {
                 x0_plus_x1[i] = x0[i] + x1[i];
                 y0_plus_y1[i] = y0[i] + y1[i];
            }

            // z3 = (x0 + x1) * (y0 + y1)
            // by recursive call to the lower level karatsuba mul
            $multiply_recursive::<SF>(&mut z3, &x0_plus_x1, &y0_plus_y1);

            // low = z0 + 2 * z2
            for i in 0..$H {
                out_low[i] = z0[i] + z2[i] + z2[i];
            }

            // high = (z3 - z2 - z0)
            let mut z1 = [SF::ZERO; $H];
            for i in 0..$H {
                z1[i] = z3[i] - z2[i] - z0[i];
            }

            // two_z2 = 2 * z2
            let mut two_z2 = z2;
            for i in 0..$H {
                two_z2[i] = two_z2[i] + two_z2[i];
            }

            // τ * (2 * z2): multiply by the previous extension generator
            let mut tau_two_z2 = [SF::ZERO; $H];
            karatsuba_level!(
                @mul_by_prev_generator $H,
                tau_two_z2,
                two_z2
            );

            // out_high = z1 + τ * (2 * z2)
            for i in 0..$H {
                out_high[i] = z1[i] + tau_two_z2[i];
            }
        }

        // Karatsuba inversion:
        //
        // t = τ * x1; s = x0 + 2 * t  (τ = previous tower generator)
        // x1^2 and x0 * s
        // denominator = x0 * s - 2 * x1^2
        // denominator^{-1}
        // out_low  = denominator_inv * s
        // out_high = - (denominator_inv * x1)
        #[inline(always)]
        pub fn $invert_current<SF: Field>(out: &mut [SF; $N], a: &[SF; $N]) {

            // split a into two halves
            let (x0s, x1s) = a.split_at($H);
            let x0: &[SF; $H] = x0s.try_into().unwrap();
            let x1: &[SF; $H] = x1s.try_into().unwrap();

            // mutably split out into two halves
            let (out_low_s, out_high_s) = out.split_at_mut($H);
            let out_low:  &mut [SF; $H] = out_low_s.try_into().unwrap();
            let out_high: &mut [SF; $H] = out_high_s.try_into().unwrap();

            // t = τ * x1; s = x0 + 2 * t
            let mut t = [SF::ZERO; $H];
            karatsuba_level!(@mul_by_prev_generator $H, t, x1);
            let mut s = [SF::ZERO; $H];
            for i in 0..$H {
                s[i] = x0[i] + t[i] + t[i];
            }

            // x1^2 and x0 * s
            // by recursive call to the lower level karatsuba mul
            let (mut x1_sq, mut x0_times_s) = ([SF::ZERO; $H], [SF::ZERO; $H]);
            $multiply_recursive::<SF>(&mut x1_sq, x1, x1);
            $multiply_recursive::<SF>(&mut x0_times_s, x0, &s);

            // denominator = x0 * s - 2 * x1^2
            let mut denominator = [SF::ZERO; $H];
            for i in 0..$H {
                denominator[i] = x0_times_s[i] - x1_sq[i] - x1_sq[i];
            }

            // denominator^{-1}
            // by recursive call to the lower level invert
            let mut denominator_inv = [SF::ZERO; $H];
            $invert_recursive::<SF>(&mut denominator_inv, &denominator);

            // out_low  = denominator_inv * s
            // by recursive call to the lower level karatsuba mul
            $multiply_recursive::<SF>(out_low, &denominator_inv, &s);

            // out_high = - (denominator_inv * x1)
            let mut tmp = [SF::ZERO; $H];
            $multiply_recursive::<SF>(&mut tmp, &denominator_inv, x1);
            for i in 0..$H {
                out_high[i] = -tmp[i];
            }
        }
    };

    // Multiply by τ, the generator of the previous extension level in the tower.
    // In coefficient form this is implemented via the trinomial reduction rules,
    // but algebraically dst = τ * src.
    (@mul_by_prev_generator $h:tt, $dst:ident, $src:ident) => {
        karatsuba_level!(@mul_by_prev_generator_impl $h, $dst, $src);
    };

    // H = 1: at the base level, multiplication by the previous generator is identity.
    (@mul_by_prev_generator_impl 1, $dst:ident, $src:ident) => {{
        $dst[0] = $src[0];
    }};

    // H = 2: multiply a0 + a1·τ by τ using τ² = 2 + 2τ.
    // τ·(a0 + a1·τ) = 2a1 + (a0 + 2a1)τ.
    (@mul_by_prev_generator_impl 2, $dst:ident, $src:ident) => {{
        $dst[0] = $src[1] + $src[1];
        $dst[1] = $src[0] + $dst[0];
    }};

    // H = 4: split a = a0 + a1·τ̂ (τ̂ = generator at H=2), compute τ·a1 recursively,
    // then τ·a = (2·a1) || (a0 + 2·(τ·a1))
    (@mul_by_prev_generator_impl 4, $dst:ident, $src:ident) => {{

        let a0: &[SF; 2] = (&$src[0..2]).try_into().unwrap();
        let a1: &[SF; 2] = (&$src[2..4]).try_into().unwrap();

        let mut tau_a1 = [SF::ZERO; 2];
        karatsuba_level!(@mul_by_prev_generator_impl 2, tau_a1, a1);

        for i in 0..2 {
            $dst[i] = $src[2+i] + $src[2+i];
            $dst[2+i] = a0[i] + tau_a1[i] + tau_a1[i];
        }
    }};

    // H = 8: same block structure as H = 4, with recursive τ on the upper half
    (@mul_by_prev_generator_impl 8, $dst:ident, $src:ident) => {{

        let a1: &[SF; 4] = (&$src[4..8]).try_into().unwrap();
        let a0: &[SF; 4] = (&$src[0..4]).try_into().unwrap();

        let mut tau_a1 = [SF::ZERO; 4];
        karatsuba_level!(@mul_by_prev_generator_impl 4, tau_a1, a1);

        for i in 0..4 {
            $dst[i] = $src[4+i] + $src[4+i];
            $dst[4+i] = a0[i] + tau_a1[i] + tau_a1[i];
        }
    }};
}

// base cases karatsuba multiplication and inversion, N=1
#[inline(always)]
fn multiply_1<SF: Field>(out: &mut [SF; 1], a: &[SF; 1], b: &[SF; 1]) {
    out[0] = a[0] * b[0];
}
#[inline(always)]
fn invert_1<SF: Field>(out: &mut [SF; 1], a: &[SF; 1]) {
    out[0] = a[0].invert();
}

karatsuba_level!(
    N=2,  H=1,
    prev  = { multiply: multiply_1, invert: invert_1 },
    names = { multiply: multiply_2, invert: invert_2 }
);
karatsuba_level!(
    N=4,  H=2,
    prev  = { multiply: multiply_2, invert: invert_2 },
    names = { multiply: multiply_4, invert: invert_4 }
);
karatsuba_level!(
    N=8,  H=4,
    prev  = { multiply: multiply_4, invert: invert_4 },
    names = { multiply: multiply_8, invert: invert_8 }
);
karatsuba_level!(
    N=16, H=8,
    prev  = { multiply: multiply_8, invert: invert_8 },
    names = { multiply: multiply_16, invert: invert_16 }
);
