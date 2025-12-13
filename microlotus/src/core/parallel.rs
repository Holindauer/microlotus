#[cfg(feature = "parallel")]
use rayon::join;

// these maybe_join functions are used to conditionally compile the execution of 
// a bunch of closures either sequentially or with each closure on its own thread.
// this could probably be a macro, but for now it will remain seperate functions
// for readability unless usage grows...
//
// spawned threads will join recursively, creating a tree of spawned threads w/ 
// concurrent execution. This is usefull when a few jobs with small worksize are
// executed sequentially, but would be too small for fine grain parallelism...

#[inline]
pub fn maybe_join2<A, B, RA, RB>(a: A, b: B) -> (RA, RB)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    RA: Send,
    RB: Send,
{
    #[cfg(feature = "parallel")] {
        join(a, b)
    }
    #[cfg(not(feature = "parallel"))] {
        (a(), b())
    }
}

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

#[inline]
pub fn maybe_join5<A, B, C, D, E, RA, RB, RC, RD, RE>(a: A, b: B, c: C, d: D, e: E) -> (RA, RB, RC, RD, RE)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    C: FnOnce() -> RC + Send,
    D: FnOnce() -> RD + Send,
    E: FnOnce() -> RE + Send,
    RA: Send,
    RB: Send,
    RC: Send,
    RD: Send,
    RE: Send,
{
    #[cfg(feature = "parallel")] { // tree of spawning threads
        let ((ra, rb), ((rc, rd), re)) = join(|| join(a, b), || join(|| join(c, d), e));
        (ra, rb, rc, rd, re)
    }
    #[cfg(not(feature = "parallel"))] {
        (a(), b(), c(), d(), e())
    }
}