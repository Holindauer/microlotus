// Declarative macro for property tests on a generic field
#[macro_export]
macro_rules! field_unit_tests {
    (
        mod $modname:ident,
        F = $F:path,
        raw = $raw:expr,
        n_bytes = $n_bytes:expr
    ) => {
        #[cfg(test)]
        mod $modname {
            use super::*;
            use ::rand::rngs::StdRng;
            use ::rand::SeedableRng;

            #[test]
            fn test_add() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);
                let c = <$F>::random(&mut rng);

                assert_eq!(a + (b + c), (a + b) + c);
                assert_eq!(a + b, b + a);
                assert_eq!(a + <$F>::ZERO, a);
            }

            #[test]
            fn test_add_assign() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);
                let mut c = a;
                c += b;
                assert_eq!(c, a + b);
            }

            #[test]
            fn test_mul() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);
                let c = <$F>::random(&mut rng);

                assert_eq!(a * (b * c), (a * b) * c);
                assert_eq!(a * b, b * a);
                assert_eq!(a * <$F>::ONE, a);
                assert_eq!(a * <$F>::ZERO, <$F>::ZERO);
            }

            #[test]
            fn test_mul_assign() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);
                let mut c = a;
                c *= b;
                assert_eq!(c, a * b);
            }

            #[test]
            fn test_sub() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);

                assert_eq!((a - b) + b, a);
                assert_eq!(a - <$F>::ZERO, a);
            }

            #[test]
            fn test_sub_assign() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);
                let mut c = a;
                c -= b;
                assert_eq!(c, a - b);
            }

            #[test]
            fn test_neg() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                let b = <$F>::random(&mut rng);

                assert_eq!(-(a + b), (-a) + (-b));
                assert_eq!(-(a - b), (-a) - (-b));
            }

            #[test]
            fn test_invert() {
                let mut rng = StdRng::seed_from_u64(0);
                let a = <$F>::random(&mut rng);
                assert_eq!(a * a.invert(), <$F>::ONE);
                assert_eq!(a.invert() * a, <$F>::ONE);
            }

            #[test]
            #[should_panic(expected = "Cannot compute inverse of zero")]
            fn test_invert_zero_panics() {
                let _ = <$F>::ZERO.invert();
            }

            #[test]
            fn test_bytes_round_trip() {
                let mut rng = StdRng::seed_from_u64(0);
                assert_eq!(<$F>::N_BYTES, $n_bytes);

                let field_element = <$F>::random(&mut rng);
                let bytes = field_element.to_bytes();
                let reconstructed = <$F>::from_bytes(&bytes);
                assert_eq!(field_element, reconstructed);
            }
        }
    };
}
