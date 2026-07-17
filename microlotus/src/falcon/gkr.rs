use crate::field::falcon::MODULUS as FALCON_MODULUS;

/// Parameters derived for the pairwise limb-add and carry circuit.
///
/// Notation matches the write-up: modulus `q`, radix `B`, ring degree `n = 2^ν`,
/// number of signatures `N = 2^μ`, and squared norm bound `β²`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(non_snake_case)]
pub struct FalconGkrParams {
    /// Falcon modulus.
    pub q: usize,
    /// Radix for limb decomposition.
    pub B: usize,
    /// Squared ℓ₂ norm bound β².
    pub beta_squared: usize,
    /// Ring degree `n = 2^ν`.
    pub n: usize,
    /// Number of signatures `N = 2^μ`.
    pub N: usize,
    /// `ν = log₂(n)`.
    pub nu: usize,
    /// `μ = log₂(N)`.
    pub mu: usize,
    /// Number of radix-`B` limbs in each LogUp table read.
    pub k_decomp: usize,
    /// Accumulator limb width after introducing the extra carry limb.
    pub k_acc: usize,

    /// Maximum number of canonical digits `d < B` whose sum is strictly below `q`.
    pub max_adds_no_carry: usize,
    /// Number of complete binary-add layers that may precede a carry layer.
    pub add_layers_per_carry: usize,
    /// Total pairwise add layers needed to collapse `2n` coefficients: `log₂(2n)`.
    pub num_add_layers: usize,
    /// Number of carry layers in the scheduled circuit.
    pub num_carry_layers: usize,
    /// Maximum carry value produced by one full carry-free add group.
    pub max_carry_value: usize,
}

#[allow(non_snake_case)]
impl FalconGkrParams {
    /// Determines limb arithmetic parameters from `(q, B, β², n, N)`.
    pub fn new(
        q: usize,
        B: usize,
        beta_squared: usize,
        n: usize,
        N: usize,
    ) -> Result<Self, String> {
        assert!(q == FALCON_MODULUS as usize);
        assert!(1 < B && B < q);
        assert!(beta_squared < q * q);
        assert!(n.is_power_of_two());
        assert!(N.is_power_of_two());

        // log_2 of N, n
        let nu = n.ilog2() as usize;
        let mu = N.ilog2() as usize;

        // For each signature, there are 2 ring elements with n coefficients so
        // there are nu + 1 add layers that must occur for n=2^n total adds
        let num_add_layers = nu + 1;

        // Every lookup output is strictly below β².

        // The unsigned magnitude of each coefficient is restricted to be < beta,
        // since any coeff equal to beta results in the l2 norm being above threshold.
        // This restricts the size of each lookup table to beta^2.
        let max_lookup_value = beta_squared as u128 - 1;

        // Determine the number of radix-B limbs to represent the max lookup value.
        let k_decomp = radix_limbs(max_lookup_value, B);

        // The maximum value that can be represented in k_decomp limbs is B^(k_decomp-1).
        let max_accumulator_value = ((2 * n) as u128).checked_mul(max_lookup_value).unwrap();

        // Determine the number of limbs needed to represent the max accumulator value.
        let k_acc = radix_limbs(max_accumulator_value, B);

        // For our parameters, this should be one more than the number of limbs
        assert!(k_acc == k_decomp + 1);

        // determine the maximum number of times we can add F_q element which are
        // at most B-1 without a modular reduction. We want this to be >= 2 in
        // order to perform the add tree. If this assert fails, set B lower.
        let max_adds_no_carry = (q - 1) / (B - 1);
        assert!(max_adds_no_carry >= 2);

        // The number of pairwise add layers that can be performed before a carry
        // must be invoked to prevent modular reduction.
        let add_layers_per_carry = max_adds_no_carry.ilog2() as usize;

        let max_inputs_per_carry = 1 << add_layers_per_carry;
        let num_carry_layers = num_add_layers.div_ceil(add_layers_per_carry);
        let max_carry_value = max_inputs_per_carry * (B - 1) / B;

        Ok(Self {
            q,
            B,
            beta_squared,
            n,
            N,
            nu,
            mu,
            k_decomp,
            k_acc,
            max_adds_no_carry,
            add_layers_per_carry,
            num_add_layers,
            num_carry_layers,
            max_carry_value,
        })
    }

    /// Circuit-layer indices at which pairwise adds occur.
    pub fn add_layers(&self) -> Vec<usize> {
        self.layer_schedule().0
    }

    /// Circuit-layer indices at which carry propagation occurs.
    ///
    /// Layer 0 is the input. The final add layer is always followed by a
    /// carry layer, even when its add group is not full.
    pub fn carry_layers(&self) -> Vec<usize> {
        self.layer_schedule().1
    }

    /// Number of original digit values accumulated into each carry.
    ///
    /// Full groups contribute `2^{add_layers_per_carry}` inputs; a trailing
    /// short group contributes fewer (e.g. `[16, 16, 4]` for 10 add layers).
    pub fn inputs_per_carry(&self) -> Vec<usize> {
        let mut inputs = Vec::with_capacity(self.num_carry_layers);
        let mut remaining_adds = self.num_add_layers;
        while remaining_adds > 0 {
            let layers = remaining_adds.min(self.add_layers_per_carry);
            inputs.push(1 << layers);
            remaining_adds -= layers;
        }
        inputs
    }

    fn layer_schedule(&self) -> (Vec<usize>, Vec<usize>) {
        let mut add_layers = Vec::with_capacity(self.num_add_layers);
        let mut carry_layers = Vec::with_capacity(self.num_carry_layers);
        let mut circuit_layer = 0;
        let mut adds_since_carry = 0;

        for add_idx in 0..self.num_add_layers {
            circuit_layer += 1;
            add_layers.push(circuit_layer);
            adds_since_carry += 1;

            let group_is_full = adds_since_carry == self.add_layers_per_carry;
            let is_final_add = add_idx + 1 == self.num_add_layers;
            if group_is_full || is_final_add {
                circuit_layer += 1;
                carry_layers.push(circuit_layer);
                adds_since_carry = 0;
            }
        }

        (add_layers, carry_layers)
    }
}

impl std::fmt::Display for FalconGkrParams {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "FalconGkrParams:\n")?;
        writeln!(f, "q                    = {}", self.q)?;
        writeln!(f, "B                    = {}", self.B)?;
        writeln!(f, "beta_squared         = {}", self.beta_squared)?;
        writeln!(f, "n                    = {}", self.n)?;
        writeln!(f, "N                    = {}", self.N)?;
        writeln!(f, "nu                   = {}", self.nu)?;
        writeln!(f, "mu                   = {}", self.mu)?;
        writeln!(f, "k_decomp             = {}", self.k_decomp)?;
        writeln!(f, "k_acc                = {}", self.k_acc)?;
        writeln!(f, "max_adds_no_carry    = {}", self.max_adds_no_carry)?;
        writeln!(f, "add_layers_per_carry = {}", self.add_layers_per_carry)?;
        writeln!(f, "inputs_per_carry     = {:?}", self.inputs_per_carry())?;
        writeln!(f, "num_add_layers       = {}", self.num_add_layers)?;
        writeln!(f, "num_carry_layers     = {}", self.num_carry_layers)?;
        writeln!(f, "max_carry_value      = {}", self.max_carry_value)?;
        writeln!(f, "add_layers           = {:?}", self.add_layers())?;
        writeln!(f, "carry_layers         = {:?}", self.carry_layers())?;
        write!(f, "}}")
    }
}

// determines the number of radix-B limbds to represent a max value
fn radix_limbs(mut max_value: u128, radix: usize) -> usize {
    let radix = radix as u128;
    let mut limbs = 1;
    while max_value >= radix {
        max_value /= radix;
        limbs += 1;
    }
    limbs
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use crate::{
        falcon::{
            logup::{FalconLogUpOracles, flatten_s0_s1},
            lookup_table::{
                BETA_SQUARED, FALCON_Q, build_decomp_squared_norm_lookup_tables,
                squared_norm_decomp,
            },
            witness::load_from_test_vectors,
        },
        field::falcon::Fp12289,
    };

    const TEST_N: usize = 32;
    const B: usize = 1 << 9;

    #[test]
    fn test_falcon_gkr_params_and_lookup_witness() {
        let witness = load_from_test_vectors(TEST_N);
        let params = FalconGkrParams::new(
            FALCON_Q as usize,
            B,
            BETA_SQUARED,
            witness.ring_degree,
            witness.num_signers,
        )
        .unwrap();

        println!("{params}");

        // Construct s(x, σ, i) from N generated Falcon signatures and perform
        // the same public-table reads that produce the GKR input limbs.
        let s = flatten_s0_s1(&witness.s0, &witness.s1);
        assert_eq!(s.len(), 2 * params.N * params.n);

        let (T0, T1, T2) = build_decomp_squared_norm_lookup_tables();
        let lookup = FalconLogUpOracles::new(&s, &T0, &T1, &T2).unwrap();

        for i in 0..s.len() {
            assert_eq!(
                [lookup.a0[i], lookup.a1[i], lookup.a2[i]],
                squared_norm_decomp(s[i]),
            );
        }

        // The fourth accumulator limb is introduced by GKR and starts at zero.
        let a3 = vec![Fp12289(0); s.len()];
        assert!(a3.iter().all(|value| value.0 == 0));
    }
}
