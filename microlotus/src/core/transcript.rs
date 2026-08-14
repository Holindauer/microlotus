use crate::field::field::Field;
use merlin;
use std::marker::PhantomData;

// transcript labels
const DATA: &[u8] = b"D";
const CHALLENGE_USIZE: &[u8] = b"U";
const CHALLENGE_FIELD_ELM: &[u8] = b"FE";
const CHALLENGE_FIELD_VEC: &[u8] = b"FV";
const CHALLENGE_VEC_LEN: &[u8] = b"VL";

#[derive(Clone)]
pub struct ProofTranscript<F: Field> {
    pub transcript: merlin::Transcript,
    _pd: PhantomData<F>,
}

impl<F: Field> ProofTranscript<F> {
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            transcript: merlin::Transcript::new(b"proof"),
            _pd: PhantomData,
        }
    }

    #[inline(always)]
    pub fn absorb_bytes(&mut self, bytes: &[u8]) {
        self.transcript.append_message(DATA, bytes);
    }

    #[inline(always)]
    pub fn absorb_field_elm(&mut self, element: F) {
        self.absorb_bytes(&element.to_bytes());
    }

    #[inline(always)]
    pub fn absorb_field_vec(&mut self, vector: &[F]) {
        let mut buf = Vec::with_capacity(vector.len() * F::N_BYTES);
        for x in vector {
            buf.extend_from_slice(&x.to_bytes());
        }
        self.absorb_bytes(&buf);
    }

    pub fn absorb_base_field_vec<SF: Field>(&mut self, vector: &[SF]) {
        let mut buf = Vec::with_capacity(vector.len() * SF::N_BYTES);
        for x in vector {
            buf.extend_from_slice(&x.to_bytes());
        }
        self.absorb_bytes(&buf);
    }

    #[inline(always)]
    pub fn squeeze_field_elm(&mut self) -> F {
        let mut bytes = vec![0u8; F::N_BYTES];
        self.transcript
            .challenge_bytes(CHALLENGE_FIELD_ELM, &mut bytes);

        F::from_bytes(&bytes)
    }

    #[inline(always)]
    pub fn squeeze_field_vector(&mut self, n_elms: usize) -> Vec<F> {
        // write the number of elements sampled
        self.transcript
            .append_message(CHALLENGE_VEC_LEN, &n_elms.to_le_bytes());

        // squeeze bytes from transcript
        let bytes_len = n_elms * F::N_BYTES;
        let mut buf = vec![0u8; bytes_len];
        self.transcript
            .challenge_bytes(CHALLENGE_FIELD_VEC, &mut buf);

        // collect into vector of field elms
        let mut out = Vec::with_capacity(n_elms);
        for chunk in buf.chunks_exact(F::N_BYTES) {
            out.push(F::from_bytes(chunk));
        }

        out
    }

    #[inline(always)]
    pub fn squeeze_usize(&mut self) -> usize {
        let size = std::mem::size_of::<usize>(); // ! may vary across architectures
        let mut bytes = vec![0u8; size];

        self.transcript.challenge_bytes(CHALLENGE_USIZE, &mut bytes);
        usize::from_le_bytes(bytes.try_into().unwrap())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::BabyBearField;

    type F = BabyBearField;

    fn test_transcript_replay_matches_with_validity(valid: bool) {
        let mut prover: ProofTranscript<F> = ProofTranscript::new();
        prover.absorb_bytes(b"0");
        if valid {
            prover.absorb_bytes(b"1");
        } else {
            prover.absorb_bytes(b"Hello World!");
        }
        let c1_prover = prover.squeeze_field_vector(3);
        prover.absorb_bytes(b"2");
        let c2_prover = prover.squeeze_field_elm();

        let mut verifier: ProofTranscript<F> = ProofTranscript::new();
        verifier.absorb_bytes(b"0");
        verifier.absorb_bytes(b"1");
        let c1_verifier = verifier.squeeze_field_vector(3);
        verifier.absorb_bytes(b"2");
        let c2_verifier = verifier.squeeze_field_elm();

        // prover, verifier squeeze same challenges
        assert_eq!(c1_prover, c1_verifier);
        assert_eq!(c2_prover, c2_verifier);
    }

    #[test]
    fn test_correct_transcript_replay_matches() {
        test_transcript_replay_matches_with_validity(true);
    }

    #[test]
    #[should_panic]
    fn test_incorrect_transcript_replay_matches() {
        test_transcript_replay_matches_with_validity(false);
    }
}
