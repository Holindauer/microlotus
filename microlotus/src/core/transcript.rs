use crate::{field::field::Field, profile};
use merlin::Transcript;
use std::{fs, marker::PhantomData, path::Path};

// transcript labels
const DATA: &[u8] = b"D";
const CHALLENGE_USIZE: &[u8] = b"U";
const CHALLENGE_FIELD_ELM: &[u8] = b"FE";
const CHALLENGE_FIELD_VEC: &[u8] = b"FV";
const CHALLENGE_VEC_LEN: &[u8] = b"VL";

#[derive(Clone)]
pub struct ProverTranscript<F: Field> {
    pub transcript: Transcript, // merlin transcript (state hash)
    pub proof: Vec<u8>,         // raw proof bytes
    _pd: PhantomData<F>,
}

#[derive(Clone)]
pub struct VerifierTranscript<F: Field> {
    pub transcript: Transcript, // merlin transcript (state hash)
    pub proof: Vec<u8>,         // raw proof bytes
    pub offset: usize,
    _pd: PhantomData<F>,
}

impl<F: Field> ProverTranscript<F> {
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            transcript: Transcript::new(b"proof"),
            proof: Vec::new(),
            _pd: PhantomData,
        }
    }

    #[inline(always)]
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        profile!("ProverTranscript::write");

        // update fiat shamir state
        self.transcript.append_message(DATA, bytes);

        // append bytes to proof
        let len = bytes.len() as u32;
        self.proof.extend_from_slice(&len.to_le_bytes());
        self.proof.extend_from_slice(bytes);
    }

    #[inline(always)]
    pub fn write_field_elm(&mut self, element: F) {
        profile!("ProverTranscript::write_field_elm");

        self.write_bytes(&element.to_bytes());
    }

    #[inline(always)]
    pub fn write_field_vec(&mut self, vector: &[F]) {
        profile!("ProverTranscript::write_field_vec");

        let mut buf = Vec::with_capacity(vector.len() * F::N_BYTES);
        for x in vector {
            buf.extend_from_slice(&x.to_bytes());
        }
        self.write_bytes(&buf);
    }

    #[inline(always)]
    pub fn sample_field_elm(&mut self) -> F {
        profile!("ProverTranscript::sample_field_elm");

        let mut bytes = vec![0u8; F::N_BYTES];
        self.transcript
            .challenge_bytes(CHALLENGE_FIELD_ELM, &mut bytes);

        debug_assert_eq!(bytes.len(), F::N_BYTES);
        F::from_bytes(&bytes)
    }

    #[inline(always)]
    pub fn sample_field_vector(&mut self, n_elms: usize) -> Vec<F> {
        profile!("ProverTranscript::sample_field_vector");

        // write the number of elements sampled
        self.transcript
            .append_message(CHALLENGE_VEC_LEN, &n_elms.to_le_bytes());

        // sample from transcript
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
    pub fn sample_usize(&mut self) -> usize {
        profile!("ProverTranscript::sample_usize");

        let size = std::mem::size_of::<usize>(); // ! may vary across architectures
        let mut bytes = vec![0u8; size];

        self.transcript.challenge_bytes(CHALLENGE_USIZE, &mut bytes);
        usize::from_le_bytes(bytes.try_into().unwrap())
    }

    #[inline(always)]
    pub fn to_verifier(self) -> VerifierTranscript<F> {
        profile!("ProverTranscript::to_verifier");

        VerifierTranscript {
            transcript: Transcript::new(b"proof"),
            proof: self.proof,
            offset: 0,
            _pd: PhantomData,
        }
    }
}

impl<F: Field> VerifierTranscript<F> {
    #[inline(always)]
    pub fn read_bytes(&mut self) -> Vec<u8> {
        profile!("VerifierTranscript::read");

        // Read length (u32)
        if self.proof.len() < self.offset + 4 {
            panic!("unexpected end of transcript: missing length");
        }

        let len_bytes = &self.proof[self.offset..self.offset + 4];
        let len = u32::from_le_bytes(len_bytes.try_into().unwrap()) as usize;
        self.offset += 4;

        // Read data
        if self.proof.len() < self.offset + len {
            panic!("unexpected end of transcript: missing data");
        }

        let data = self.proof[self.offset..self.offset + len].to_vec();
        self.offset += len;

        // Append to Merlin transcript (must match prover's transcript state)
        self.transcript.append_message(DATA, &data);

        data
    }

    #[inline(always)]
    pub fn read_field_elm(&mut self) -> F {
        profile!("VerifierTranscript::read_field_elm");
        F::from_bytes(&self.read_bytes())
    }

    #[inline(always)]
    pub fn read_field_vec(&mut self) -> Vec<F> {
        profile!("VerifierTranscript::read_field_vec");
        let bytes = self.read_bytes();
        bytes
            .chunks(F::N_BYTES)
            .map(|chunk| F::from_bytes(chunk))
            .collect()
    }

    #[inline(always)]
    pub fn sample_field_elm(&mut self) -> F {
        profile!("VerifierTranscript::sample_field_elm");

        let mut bytes = vec![0u8; F::N_BYTES];
        self.transcript
            .challenge_bytes(CHALLENGE_FIELD_ELM, &mut bytes);

        debug_assert_eq!(bytes.len(), F::N_BYTES);
        F::from_bytes(&bytes)
    }

    #[inline(always)]
    pub fn sample_field_vector(&mut self, n_elms: usize) -> Vec<F> {
        profile!("VerifierTranscript::sample_field_vector");

        // write the number of elements sampled
        self.transcript
            .append_message(CHALLENGE_VEC_LEN, &n_elms.to_le_bytes());

        // sample from transcript
        let bytes_len = n_elms * F::N_BYTES;
        let mut buf = vec![0u8; bytes_len];
        self.transcript
            .challenge_bytes(CHALLENGE_FIELD_VEC, &mut buf);

        // collect into field vec
        let mut out = Vec::with_capacity(n_elms);
        for chunk in buf.chunks_exact(F::N_BYTES) {
            out.push(F::from_bytes(chunk));
        }

        out
    }

    #[inline(always)]
    pub fn sample_usize(&mut self) -> usize {
        profile!("VerifierTranscript::sample_usize");

        let size = std::mem::size_of::<usize>(); // ! this may vary on different architectures
        let mut bytes = vec![0u8; size];

        self.transcript.challenge_bytes(CHALLENGE_USIZE, &mut bytes);

        usize::from_le_bytes(bytes.try_into().unwrap())
    }

    pub fn save_proof<P: AsRef<Path>>(&self, path: P) -> Result<(), Box<dyn std::error::Error>> {
        profile!("VerifierTranscript::save_proof");
        fs::write(path, &self.proof)?;
        Ok(())
    }

    pub fn load_proof<P: AsRef<Path>>(path: P) -> Result<Self, Box<dyn std::error::Error>> {
        profile!("VerifierTranscript::load_proof");

        Ok(VerifierTranscript {
            transcript: Transcript::new(b"proof"),
            proof: fs::read(path)?,
            offset: 0,
            _pd: PhantomData,
        })
    }

    pub fn n_bytes(&self) -> usize {
        self.proof.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::BabyBearField;

    type F = BabyBearField;

    #[test]
    fn writer_then_reader_roundtrip() {
        let mut prover: ProverTranscript<F> = ProverTranscript::new();
        prover.write_bytes(b"commit 0");
        prover.write_bytes(b"commit 1");
        let ch_p = prover.sample_field_vector(3);
        prover.write_bytes(b"commit 2");

        let mut vr = prover.to_verifier();
        assert_eq!(vr.read_bytes(), b"commit 0");
        assert_eq!(vr.read_bytes(), b"commit 1");
        let ch_v = vr.sample_field_vector(3);
        assert_eq!(ch_p, ch_v);
        assert_eq!(vr.read_bytes(), b"commit 2");
    }

    #[test]
    fn deterministic_across_runs() {
        let mut a: ProverTranscript<F> = ProverTranscript::new();
        a.write_bytes(b"A");
        let ca = a.sample_field_vector(4);

        let mut b: ProverTranscript<F> = ProverTranscript::new();
        b.write_bytes(b"A");
        let cb = b.sample_field_vector(4);

        assert_eq!(ca, cb);
    }

    #[test]
    fn save_and_load_transcript() {
        // Create a test transcript
        let mut prover: ProverTranscript<F> = ProverTranscript::new();
        prover.write_bytes(b"commit 0");
        prover.write_bytes(b"commit 1");
        let challenges = prover.sample_field_vector(3);
        prover.write_bytes(b"commit 2");
        prover.write_field_elm(crate::field::baby_bear::BabyBearField(123));
        prover.write_field_vec(&[
            crate::field::baby_bear::BabyBearField(1),
            crate::field::baby_bear::BabyBearField(2),
            crate::field::baby_bear::BabyBearField(3),
        ]);

        // Convert to verifier transcript first
        let verifier_transcript = prover.to_verifier();

        // Save to file
        let test_file = "test_proof.bin";
        verifier_transcript.save_proof(test_file).unwrap();

        // Load from file
        let mut verifier = VerifierTranscript::<F>::load_proof(test_file).unwrap();

        // Verify the loaded transcript matches the original
        assert_eq!(verifier.read_bytes(), b"commit 0");
        assert_eq!(verifier.read_bytes(), b"commit 1");
        let loaded_challenges = verifier.sample_field_vector(3);
        assert_eq!(challenges, loaded_challenges);
        assert_eq!(verifier.read_bytes(), b"commit 2");
        assert_eq!(
            verifier.read_field_elm(),
            crate::field::baby_bear::BabyBearField(123)
        );
        let loaded_field_vec = verifier.read_field_vec();
        assert_eq!(
            loaded_field_vec,
            vec![
                crate::field::baby_bear::BabyBearField(1),
                crate::field::baby_bear::BabyBearField(2),
                crate::field::baby_bear::BabyBearField(3)
            ]
        );

        // Clean up test file
        fs::remove_file(test_file).unwrap();
    }
}
