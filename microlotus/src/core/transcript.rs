use crate::{field::field::Field, profile};
use rand::{rngs::StdRng, RngCore, SeedableRng};
use std::{fs, path::Path, marker::PhantomData};
use bytemuck::{Pod, Zeroable, bytes_of, from_bytes};

/// Shamelessly insecure deterministic transcript for non-interactive proofs.
/// The API matches that for fiat shamir and should be straightforward to replace 
/// the internal logic while maintaining the same API.
/// 
/// A deterministic seed is used to ensure consistent behavior across runs.
#[derive(Clone, Debug)]
enum Entry {
    Data(Vec<u8>),
    Challenge(Vec<u8>),
}

/// POD-compatible header for transcript serialization
#[repr(C)]
#[derive(Clone, Copy, Debug, Pod, Zeroable)]
struct TranscriptHeader {
    num_entries: u64,
}

/// POD-compatible entry header for each transcript entry
#[repr(C)]
#[derive(Clone, Copy, Debug, Pod, Zeroable)]
struct EntryHeader {
    data_len: u32,     // Length of the data
    tag: u32,          // 0 = Data, 1 = Challenge
}


/// The prover will create a ProverTranscript, write to it, and then convert 
/// it to a VerifierTranscript after the full proof has been written to the log. 
#[derive(Clone, Debug)]
pub struct ProverTranscript<F: Field> {
    rng: StdRng,
    log: Vec<Entry>,
    _pd: PhantomData<F>,
}

#[derive(Clone, Debug)]
pub struct VerifierTranscript<F: Field> {
    log: Vec<Entry>,
    position: usize,
    _pd: PhantomData<F>,
}

impl<F: Field> ProverTranscript<F> {
    #[inline(always)]
    pub fn new(seed: u64) -> Self {
        Self {
            rng: StdRng::seed_from_u64(seed),
            log: Vec::new(),
            _pd: PhantomData,
        }
    }

    #[inline(always)]
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        profile!("ProverTranscript::write");
        self.log.push(Entry::Data(bytes.to_vec()));
    }

    // serilize single field element to bytes and write to transcript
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
        self.log.push(Entry::Data(buf));
    }

    #[inline(always)]
    pub fn sample_field_elm(&mut self) -> F {
        profile!("ProverTranscript::sample_field_elm");
        let bytes = rng_bytes::<F>(&mut self.rng);
        self.log.push(Entry::Challenge(bytes.clone()));
        F::from_bytes(&bytes)
    }

    #[inline(always)]
    pub fn sample_field_vector(&mut self, k: usize) -> Vec<F> {
        profile!("ProverTranscript::sample_field_vector");
        let bytes_len = k * F::N_BYTES;
        let mut buf = vec![0u8; bytes_len];
        self.rng.fill_bytes(&mut buf);
        self.log.push(Entry::Challenge(buf.clone()));
        let mut out = Vec::with_capacity(k);
        for chunk in buf.chunks_exact(F::N_BYTES) {
            out.push(F::from_bytes(chunk));
        }
        out
    }

    #[inline(always)]
    pub fn sample_usize(&mut self) -> usize {
        profile!("ProverTranscript::sample_usize");

        let mut bytes = vec![0u8; std::mem::size_of::<usize>()];
        let mut filled = 0;
        while filled < bytes.len() {
            let r = self.rng.next_u64().to_le_bytes();
            let take = (bytes.len() - filled).min(8);
            bytes[filled..filled + take].copy_from_slice(&r[..take]);
            filled += take;
        }
        
        let bytes_for_log = bytes.clone();
        let result = usize::from_le_bytes(bytes.try_into().unwrap());
        self.log.push(Entry::Challenge(bytes_for_log));
        result
    }

    #[inline(always)]
    pub fn to_verifier(self) -> VerifierTranscript<F> {
        profile!("ProverTranscript::to_verifier");
        
        VerifierTranscript {
            log: self.log,
            position: 0,
            _pd: PhantomData,
        }
    }
}

impl<F: Field> VerifierTranscript<F> {
    #[inline(always)]
    pub fn read_bytes(&mut self) -> Vec<u8> {
        profile!("VerifierTranscript::read");
        
        match self.log.get(self.position) {
            Some(Entry::Data(d)) => {
                self.position += 1;
                d.clone()
            }
            Some(Entry::Challenge(_)) => panic!("expected data, got challenge"),
            None => panic!("unexpected end of transcript"),
        }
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
        bytes.chunks(F::N_BYTES).map(|chunk| F::from_bytes(chunk)).collect()
    }

    #[inline(always)]
    pub fn sample_field_elm(&mut self) -> F {
        profile!("VerifierTranscript::sample_field_elm");
        
        let bytes = match self.log.get(self.position) {
            Some(Entry::Challenge(bytes)) => bytes.clone(),
            Some(Entry::Data(_)) => panic!("expected challenge, got data"),
            None => panic!("unexpected end of transcript"),
        };
        debug_assert_eq!(bytes.len(), F::N_BYTES);
        self.position += 1;
        
        F::from_bytes(&bytes)
    }

    #[inline(always)]
    pub fn sample_field_vector(&mut self, k: usize) -> Vec<F> {
        profile!("VerifierTranscript::sample_field_vector");

        let bytes = match self.log.get(self.position) {
            Some(Entry::Challenge(bytes)) => bytes,
            Some(Entry::Data(_)) => panic!("expected challenge, got data"),
            None => panic!("unexpected end of transcript"),
        };
        debug_assert_eq!(bytes.len(), k * F::N_BYTES);
        self.position += 1;
    
        let mut out = Vec::with_capacity(k);
        for chunk in bytes.chunks_exact(F::N_BYTES) {
            out.push(F::from_bytes(chunk));
        }
        out
    }

    #[inline(always)]
    pub fn sample_usize(&mut self) -> usize {
        profile!("VerifierTranscript::sample_usize");
        
        let bytes = match self.log.get(self.position) {
            Some(Entry::Challenge(bytes)) => bytes.clone(),
            Some(Entry::Data(_)) => panic!("expected challenge, got data"),
            None => panic!("unexpected end of transcript"),
        };

        self.position += 1;
        usize::from_le_bytes(bytes.try_into().unwrap())
    }

    /// Save the proof to a file as raw bytes using bytemuck POD serialization
    pub fn save_proof<P: AsRef<Path>>(&self, path: P) -> Result<(), Box<dyn std::error::Error>> {
        profile!("VerifierTranscript::save_proof");
        
        // Calculate total size needed
        let mut total_size = std::mem::size_of::<TranscriptHeader>();
        for entry in &self.log {
            total_size += std::mem::size_of::<EntryHeader>();
            match entry {
                Entry::Data(data) => total_size += data.len(),
                Entry::Challenge(challenge) => total_size += challenge.len(),
            }
        }
        
        // Allocate buffer and write directly
        let mut buffer = Vec::with_capacity(total_size);
        
        // Write header using bytemuck
        let header = TranscriptHeader {
            num_entries: self.log.len() as u64,
        };
        buffer.extend_from_slice(bytes_of(&header));
        
        // Write each entry
        for entry in &self.log {
            match entry {
                Entry::Data(data) => {
                    let entry_header = EntryHeader {
                        data_len: data.len() as u32,
                        tag: 0,
                    };
                    buffer.extend_from_slice(bytes_of(&entry_header));
                    buffer.extend_from_slice(data);
                }
                Entry::Challenge(challenge) => {
                    let entry_header = EntryHeader {
                        data_len: challenge.len() as u32,
                        tag: 1,
                    };
                    buffer.extend_from_slice(bytes_of(&entry_header));
                    buffer.extend_from_slice(challenge);
                }
            }
        }
        
        // Write buffer to file in one operation
        fs::write(path, buffer)?;
        Ok(())
    }

    /// Load a proof from a file using bytemuck POD deserialization
    pub fn load_proof<P: AsRef<Path>>(path: P) -> Result<Self, Box<dyn std::error::Error>> {
        profile!("VerifierTranscript::load_proof");
        
        // Read entire file into memory
        let data = fs::read(path)?;
        let mut offset = 0;
        
        // Read header using bytemuck
        if data.len() < std::mem::size_of::<TranscriptHeader>() {
            return Err("File too small to contain header".into());
        }
        
        let header = from_bytes::<TranscriptHeader>(&data[offset..offset + std::mem::size_of::<TranscriptHeader>()]);
        offset += std::mem::size_of::<TranscriptHeader>();
        
        let num_entries = header.num_entries as usize;
        let mut log = Vec::with_capacity(num_entries);
        
        // Read each entry
        for _ in 0..num_entries {
            if data.len() < offset + std::mem::size_of::<EntryHeader>() {
                return Err("File truncated at entry header".into());
            }
            
            let entry_header = from_bytes::<EntryHeader>(&data[offset..offset + std::mem::size_of::<EntryHeader>()]);
            offset += std::mem::size_of::<EntryHeader>();
            
            let data_len = entry_header.data_len as usize;
            if data.len() < offset + data_len {
                return Err("File truncated at entry data".into());
            }
            
            let entry_data = data[offset..offset + data_len].to_vec();
            offset += data_len;
            
            match entry_header.tag {
                0 => log.push(Entry::Data(entry_data)),
                1 => log.push(Entry::Challenge(entry_data)),
                _ => return Err("Invalid entry tag".into()),
            }
        }
        
        Ok(VerifierTranscript {
            log,
            position: 0,
            _pd: PhantomData,
        })
    }
}

fn rng_bytes<F: Field>(rng: &mut StdRng) -> Vec<u8> {
    let mut out = vec![0u8; F::N_BYTES];
    let mut filled = 0;
    while filled < out.len() {
        let r = rng.next_u64().to_le_bytes();
        let take = (out.len() - filled).min(8);
        out[filled..filled + take].copy_from_slice(&r[..take]);
        filled += take;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::BabyBearField;

    type F = BabyBearField;

    #[test]
    fn writer_then_reader_roundtrip() {
        let mut prover: ProverTranscript<F> = ProverTranscript::new(42);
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
        let mut a: ProverTranscript<F> = ProverTranscript::new(123);
        a.write_bytes(b"A");
        let ca = a.sample_field_vector(4);

        let mut b: ProverTranscript<F> = ProverTranscript::new(123);
        b.write_bytes(b"A");
        let cb = b.sample_field_vector(4);

        assert_eq!(ca, cb);
    }

    #[test]
    fn save_and_load_transcript() {
        // Create a test transcript
        let mut prover: ProverTranscript<F> = ProverTranscript::new(42);
        prover.write_bytes(b"commit 0");
        prover.write_bytes(b"commit 1");
        let challenges = prover.sample_field_vector(3);
        prover.write_bytes(b"commit 2");
        prover.write_field_elm(crate::field::baby_bear::BabyBearField(123));
        prover.write_field_vec(&[
            crate::field::baby_bear::BabyBearField(1), 
            crate::field::baby_bear::BabyBearField(2), 
            crate::field::baby_bear::BabyBearField(3)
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
        assert_eq!(verifier.read_field_elm(), crate::field::baby_bear::BabyBearField(123));
        let loaded_field_vec = verifier.read_field_vec();
        assert_eq!(loaded_field_vec, vec![
            crate::field::baby_bear::BabyBearField(1), 
            crate::field::baby_bear::BabyBearField(2), 
            crate::field::baby_bear::BabyBearField(3)
        ]);

        // Clean up test file
        fs::remove_file(test_file).unwrap();
    }
}
