use crate::core::utils::Error;
use crate::field::field::Field;
use crate::iopp::merkle_tree::MerkleTree;

/// Canonical compact byte encoding for proof objects.
///
/// Proofs serialize to a tight byte string: length prefixes are 4-byte little-endian
/// `u32` values, field elements use exactly `F::N_BYTES`, and only populated Merkle
/// proof entries are written (no reserved header space or alignment padding).
pub trait ProofBytes {
    fn write_proof(&self, out: &mut Vec<u8>);

    fn to_proof_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_proof(&mut out);
        out
    }

    fn proof_size_bytes(&self) -> usize {
        self.to_proof_bytes().len()
    }
}

#[inline]
pub fn write_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
pub fn write_field<F: Field>(out: &mut Vec<u8>, field: F) {
    let bytes = field.to_bytes();
    debug_assert_eq!(bytes.len(), F::N_BYTES);
    out.extend_from_slice(&bytes);
}

#[inline]
pub fn write_field_slice<F: Field>(out: &mut Vec<u8>, fields: &[F]) {
    write_u32(out, fields.len() as u32);
    for field in fields {
        write_field(out, *field);
    }
}

#[inline]
pub fn write_field_matrix<F: Field>(out: &mut Vec<u8>, rows: &[Vec<F>]) {
    write_u32(out, rows.len() as u32);
    for row in rows {
        write_field_slice(out, row);
    }
}

#[inline]
pub fn write_byte_slice(out: &mut Vec<u8>, bytes: &[u8]) {
    write_u32(out, bytes.len() as u32);
    out.extend_from_slice(bytes);
}

#[inline]
pub fn write_digest<MT: MerkleTree>(out: &mut Vec<u8>, digest: &MT::Digest) {
    out.extend_from_slice(&MT::digest_to_bytes(digest));
}

#[inline]
pub fn serialized_len(f: impl FnOnce(&mut Vec<u8>)) -> usize {
    let mut out = Vec::new();
    f(&mut out);
    out.len()
}

pub struct ProofReader<'a> {
    input: &'a [u8],
    offset: usize,
}

impl<'a> ProofReader<'a> {
    pub fn new(input: &'a [u8]) -> Self {
        Self { input, offset: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.input.len().saturating_sub(self.offset)
    }

    pub fn consumed(&self) -> usize {
        self.offset
    }

    pub fn finish(self) -> Result<(), Error> {
        if self.remaining() != 0 {
            return Err(format!(
                "trailing {} bytes in proof encoding",
                self.remaining()
            )
            .into());
        }
        Ok(())
    }

    fn read_exact(&mut self, len: usize) -> Result<&[u8], Error> {
        if self.remaining() < len {
            return Err(format!(
                "proof encoding truncated: expected {} bytes, got {}",
                len,
                self.remaining()
            )
            .into());
        }
        let slice = &self.input[self.offset..self.offset + len];
        self.offset += len;
        Ok(slice)
    }

    pub fn read_u8(&mut self) -> Result<u8, Error> {
        Ok(self.read_exact(1)?[0])
    }

    pub fn read_u32(&mut self) -> Result<u32, Error> {
        let bytes = self.read_exact(4)?;
        Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
    }

    pub fn read_field<F: Field>(&mut self) -> Result<F, Error> {
        let bytes = self.read_exact(F::N_BYTES)?;
        Ok(F::from_bytes(bytes))
    }

    pub fn read_field_slice<F: Field>(&mut self) -> Result<Vec<F>, Error> {
        let len = self.read_u32()? as usize;
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.read_field()?);
        }
        Ok(out)
    }

    pub fn read_field_matrix<F: Field>(&mut self) -> Result<Vec<Vec<F>>, Error> {
        let rows = self.read_u32()? as usize;
        let mut out = Vec::with_capacity(rows);
        for _ in 0..rows {
            out.push(self.read_field_slice()?);
        }
        Ok(out)
    }

    pub fn read_byte_slice(&mut self) -> Result<Vec<u8>, Error> {
        let len = self.read_u32()? as usize;
        Ok(self.read_exact(len)?.to_vec())
    }

    pub fn read_digest<MT: MerkleTree>(&mut self) -> Result<MT::Digest, Error> {
        let probe = MT::digest_from_bytes(&[0u8; 32]);
        let len = MT::digest_to_bytes(&probe).len();
        let bytes = self.read_exact(len)?;
        Ok(MT::digest_from_bytes(bytes))
    }
}
