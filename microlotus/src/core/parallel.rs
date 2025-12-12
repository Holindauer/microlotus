#[cfg(feature = "parallel")]
use rayon::join;

#[inline]
pub fn maybe_join3<A, B, C, RA, RB, RC>(a: A, b: B, c: C) -> (RA, RB, RC)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    C: FnOnce() -> RC + Send,
    RA: Send,
    RB: Send,
    RC: Send,
{
    #[cfg(feature = "parallel")] { // tree of spawning threads
        let (ra, (rb, rc)) = join(a, || join(b, c));
        (ra, rb, rc)
    }
    #[cfg(not(feature = "parallel"))] {
        (a(), b(), c())
    }
}

#[inline]
pub fn maybe_join4<A, B, C, D, RA, RB, RC, RD>(a: A, b: B, c: C, d: D) -> (RA, RB, RC, RD)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    C: FnOnce() -> RC + Send,
    D: FnOnce() -> RD + Send,
    RA: Send,
    RB: Send,
    RC: Send,
    RD: Send,
{
    #[cfg(feature = "parallel")] { // tree of spawning threads
        let ((ra, rb), (rc, rd)) = join(|| join(a, b), || join(c, d));
        (ra, rb, rc, rd)
    }
    #[cfg(not(feature = "parallel"))] {
        (a(), b(), c(), d())
    }
}