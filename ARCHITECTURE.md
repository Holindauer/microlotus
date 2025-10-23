# Software Architecture and Design Principles

This repository implements a general purpose SNARK and associated primitives. The following design principles are used throughout.

### Field Agnostic

- Protocol implementations are designed to be as modular and field agnostic as possible. 

- Protocols implementations specify mathematical assumptions in their interfaces. For example, a truly field agnostic protocol will have interfaces that generically refer to the Field trait. If a protocol only works over a specific field, the interface types will refer to specific structs or trait implementations.

### Prover/Verifier Design

Protocol implementations follow this general format:

- Prover and verifier are separate implementations. 
- Protocols are non-interactive.  
- Prover implementations can be stateful and must implement a generic interface for the specific protocol.
- Verifier implementations are pure functions that accept only a transcript or agreed upon parameters. The expectation of the verifier is that the transcript contains all the necessary proof artifacts needed to verify the proof.

# Crates

The *src* directory contains the following crates

- [core](microlotus/src/core)
- [field](microlotus/src/field)
- [iopp](microlotus/src/iopp)
- [pcs](microlotus/src/pcs)
- [snark](microlotus/src/snark)
- [sumcheck](microlotus/src/sumcheck)

# Field Library

The [field](microlotus/src/field) crate is the most fundamental dependency in this library. It contains implementations and abstractions for finite fields.

### Core Field Traits

- The **Field** trait in [**microlotus::field::field**](microlotus/src/field/field.rs) specifies standard operations all fields must implement.

- The **ExtensionField<F: Field>** trait in [**microlotus::field::extension_field**](microlotus/src/field/extension_field.rs) implements **Field**. It also contains a generic field type **F** that refers to its base field. Internally, extension field elements operate on a collection of subfield elements. 


This library makes heavy use of extension field arithmetic in certain protocols. All protocols are defined generically over a *Field*. If the field is an *ExtensionField* it likely relies on the methods provided by *ExtensionField* for accessing/manipulating its subfield elements at the protocol level.

### Supported Fields

- [Fermat Prime Field $\mathbb{Z}_{257}$](microlotus/src/field/fermat.rs)
- [Tower Field over $\mathbb{Z}_{257}$](microlotus/src/field/fermat_tower.rs)
- [Baby Bear $\mathbb{Z}_{2^{31} - 2^{27} + 1}$](microlotus/src/field/baby_bear.rs)

The $\mathbb{Z}_{257}$ tower implements karatsuba for multiplication. A macro is used to unroll recursion while keeping the implementation on the stack.

# Core Library

The [core](microlotus/src/core) crate contains various utilities that are not protocol specific. The *core* crate serves two primary purposes. 

- Field agnostic math operations
- Protocol agnostic utilities (for ex. transcript API for non interactive proofs).

### Transcript API

Regarding the transcript API. The prover will initialize a **ProverTranscript<F: Field>** struct, which is an append-only buffer that can also non-interactively sample field elements. The random sampling is deterministic and impacted by the state of the transcript at the time of sampling.

Once the prover has finished writing to the the ProverTranscript, it will call **.to_verifier()**, which converts the **ProverTranscript<F>** to a **VerifierTranscript<F>**. This will make the transcript read-only, and allow the verifier to sample the same deterministic randomness the prover did during proof generation.

Currently, the transcript mimics the behavior of fiat-shamir, but is not currently implemented with fiat-shamir. This functionality will be implemented at some point.

# Sumcheck Library

The [sumcheck](microlotus/src/sumcheck) crate contains sumcheck abstractions and implementations.

The [SumcheckProver](microlotus/src/sumcheck/sumcheck.rs) trait specifies a minimal sumcheck interface that can be used generically as a sub-protocol in larger protocols. 

    pub trait SumcheckProver<F: Field> {
        fn execute(&mut self) -> Result<Vec<F>, Error>;
        fn fold(&mut self, challenge: F) -> Result<(), Error>;
        fn finalize(self) -> Result<Vec<F>, Error>;
    }

There are various sumcheck/zerocheck implementations and optimizations in this crate as well.

# IOPP Library

The [iopp](microlotus/src/iopp) crate contains a self contained non-interactive FRI prover. This also includes the primitives necessary for instantiating FRI such as merkle trees and the encoding scheme. 

- [fri.rs](microlotus/src/iopp/fri.rs)
- [merkle_tree.rs](microlotus/src/iopp/merkle_tree.rs)
- [random_foldable_code.rs](microlotus/src/iopp/random_foldable_code.rs)

FRI is defined generically over a Field and MerkleTree and is used throughout this library to make commitments. 

The encoding scheme is expected to be accessible via a shared immutable lifetime reference stored as a data member within the trait implementation.

Random foldable codes are generally expected to be the encoding scheme throughout the repo. Certain upstream protocols over extension fields will expect only random foldable code commitments due to it enabling commitments in certain 'FFT unfriendly' fields.

However, the FRIProver trait is generic enough that the encoding scheme can be changed if needed. But currently, this must be done at the instance level of abstraction.

    pub trait FRIProver<F: Field, MT: MerkleTree> 
    {
        fn commit(
            &mut self, 
            polynomial: &[F], 
            transcript: &mut ProverTranscript<F>
        ) -> Result<(), Error>;

        fn fold(
            &mut self, 
            challenge: F, 
            transcript: &mut ProverTranscript<F>
        ) -> Result<(), Error>;

        fn prove_queries(
            &mut self, 
            num_queries: usize, 
            transcript: 
            &mut ProverTranscript<F>
        ) -> Result<(), Error>;

        fn finalize(
            &self, 
            transcript: &mut ProverTranscript<F>
        ) -> Result<F, Error>;
    }

Merkle trees are also defined generically over a hash function. Merkle trees are not specific to a field, and operate over bytes.

    pub trait MerkleTree {
        type Digest;

        fn new() -> Self;

        fn ingest_data(&mut self, data: &[&[u8]]);

        fn build_tree(&mut self);

        fn compute_root(&mut self) -> Self::Digest;

        fn inclusion_proof(&mut self, data: &[u8]) -> InclusionProof;

        fn verify_inclusion_proof(
            data: &[u8], 
            proof: 
            &InclusionProof, 
            root: &Self::Digest
        ) -> bool;

        fn digest_to_bytes(
            &self, 
            digest: &Self::Digest
        ) -> Vec<u8>;
    }


# PCS Library

To enable upstream SNARK implementations to easily swap their polynomial commitment scheme, the PCSProver trait defines a generic interface for making non-interactive PCS proofs. 

    pub trait PCSProver<'a, F, MT>
    where
        F: Field,
        MT: MerkleTree,
    {
        fn commit(&mut self,
            mle: &Vec<F>,
            encoding_scheme: &'a RandomFoldableCode<F>,
            transcript: &mut ProverTranscript<F>,
        ) -> Result<(), Error>;
        
        fn set_eval_claim(&mut self, eval_claim: F);

        fn set_mle(&mut self, mle: Vec<F>);

        fn set_eval_point(&mut self, eval_point: Vec<F>);

        fn setup_sumcheck(
            &mut self, 
            eval_claim: F, 
            mle: Vec<F>, 
            transparent_mle: Vec<F>
        );

        fn read_commitment(transcript: &mut VerifierTranscript<F>) -> Result<KeccakDigest, Error> {
            Ok(KeccakDigest(transcript.read_bytes().try_into().unwrap()))
        }

        fn prove_non_interactive(
            self, 
            transcript: &mut ProverTranscript<F>
        ) -> Result<(), Error>;
    }


Note that the following methods are intended to be called in a particular order. 

-  **commit()** method should be called first. In most cases, the verifier will expect that the first data written to the transcript is a commitment. 
- **set_eval_claim()**, **set_mle()**, **set_eval_point()**, and **setup_sumcheck()** are protocol specific helper methods. It is not necessary that all these methods implement all of these methods, only those necessary for the protocol. However, depending on usage in upstream protocols, implementations of these methods may be expected.
- **prove_non_interactive()** should be called last. It will consume the prover object. All setup should be performed prior or internal to this call.

### Supported Protocols

- Basefold
- Ring Switched Basefold 
- Packed Basefold (TODO)

# SNARK Library

The [snark](microlotus/src/snark) crate contains three main components for writing SNARK proofs.

- [Circuit builder](microlotus/src/snark/circuit.rs)
- A [SpeedySpartan SNARK prover trait](microlotus/src/snark/speedy_spartan.rs) generic to PCS. This trait contains core protocol functionality aside from the specifics on proving and verifying openings.
- PCS specific trait implementations of SpeedySpartan. For example, [SpeedySpartanBasefold](microlotus/src/snark/speedy_spartan_basefold.rs) implements the methods necessary for making commitments, proving, and verifying basefold openings in the broader SpeedySpartan context.