use crate::core::proof_bytes::{ProofBytes, ProofReader, write_field_matrix, write_field_slice};
use crate::core::utils::Error;
use crate::field::{
    extension_field::ExtensionField,
    field::Field,
    BabyBearField, Fp12289, Fp257, Fp65537, GoldilocksField, OddPrimeTower8, OddPrimeTower16,
    TrinomialTower8, TrinomialTower16, UnivariateExtension,
};
use crate::iopp::merkle_tree::{MerkleTree, MultiInclusionProof};

/// One node in a proof-size report. Optional `note` carries human-readable detail
/// (degree, counts, encoding overhead, etc.).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofSizeComponent {
    pub name: String,
    pub bytes: usize,
    pub note: Option<String>,
    pub children: Vec<ProofSizeComponent>,
}

impl ProofSizeComponent {
    pub fn leaf(name: impl Into<String>, bytes: usize) -> Self {
        Self {
            name: name.into(),
            bytes,
            note: None,
            children: Vec::new(),
        }
    }

    pub fn nested(name: impl Into<String>, children: Vec<ProofSizeComponent>) -> Self {
        let bytes = children.iter().map(|c| c.bytes).sum();
        Self {
            name: name.into(),
            bytes,
            note: None,
            children,
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofFieldEncoding {
    pub tower_type: String,
    pub tower_bytes: usize,
    pub log_ext_degree: usize,
    pub ext_degree: usize,
    pub base_field_type: String,
    pub base_field_bytes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofProtocolParam {
    pub label: String,
    pub value: String,
}

impl ProofProtocolParam {
    pub fn new(label: impl Into<String>, value: impl Into<String>) -> Self {
        Self {
            label: label.into(),
            value: value.into(),
        }
    }
}

pub struct ProofSizeReport {
    pub field_encoding: Option<ProofFieldEncoding>,
    pub protocol_params: Vec<ProofProtocolParam>,
    pub total_bytes: usize,
    pub components: Vec<ProofSizeComponent>,
}

impl ProofSizeReport {
    pub fn with_protocol_params(
        mut self,
        params: impl IntoIterator<Item = ProofProtocolParam>,
    ) -> Self {
        self.protocol_params = params.into_iter().collect();
        self
    }
}

pub fn field_type_name<F: Field>() -> &'static str {
    std::any::type_name::<F>()
}

pub fn display_type_name(full: &str) -> String {
    let mut s = full.to_string();
    for prefix in [
        "microlotus::field::",
        "tower::odd_prime::",
        "tower::trinomial::",
        "fermat::",
        "falcon::",
        "univariate::",
    ] {
        s = s.replace(prefix, "");
    }
    s
}

pub fn encoding_for_field<F: Field>() -> ProofFieldEncoding {
    ProofFieldEncoding {
        tower_type: display_type_name(field_type_name::<F>()),
        tower_bytes: F::N_BYTES,
        log_ext_degree: 0,
        ext_degree: 1,
        base_field_type: display_type_name(field_type_name::<F>()),
        base_field_bytes: F::N_BYTES,
    }
}

pub fn encoding_for_extension<K, SF>() -> ProofFieldEncoding
where
    K: ExtensionField<SF>,
    SF: Field,
{
    ProofFieldEncoding {
        tower_type: display_type_name(field_type_name::<K>()),
        tower_bytes: K::N_BYTES,
        log_ext_degree: K::LOG_DEGREE,
        ext_degree: 1 << K::LOG_DEGREE,
        base_field_type: display_type_name(field_type_name::<SF>()),
        base_field_bytes: SF::N_BYTES,
    }
}

/// Field types that can report tower/base encoding metadata for proof-size output.
pub trait ProofEncodingField: Field {
    fn proof_encoding() -> ProofFieldEncoding;
}

macro_rules! impl_proof_encoding_base_field {
    ($($field:ty),+ $(,)?) => {
        $(
            impl ProofEncodingField for $field {
                fn proof_encoding() -> ProofFieldEncoding {
                    encoding_for_field::<$field>()
                }
            }
        )+
    };
}

macro_rules! impl_proof_encoding_odd_prime_tower {
    ($tower:ident) => {
        impl<SF: crate::field::tower::odd_prime::OddPrimeTowerSubfield> ProofEncodingField
            for $tower<SF>
        {
            fn proof_encoding() -> ProofFieldEncoding {
                encoding_for_extension::<$tower<SF>, SF>()
            }
        }
    };
}

macro_rules! impl_proof_encoding_univariate_tower {
    ($tower:ident) => {
        impl<SF: Field> ProofEncodingField for $tower<SF> {
            fn proof_encoding() -> ProofFieldEncoding {
                encoding_for_extension::<$tower<SF>, SF>()
            }
        }
    };
}

impl_proof_encoding_base_field!(BabyBearField, Fp12289, Fp257, Fp65537, GoldilocksField);
impl_proof_encoding_odd_prime_tower!(OddPrimeTower8);
impl_proof_encoding_odd_prime_tower!(OddPrimeTower16);
impl_proof_encoding_univariate_tower!(UnivariateExtension);

macro_rules! impl_proof_encoding_trinomial_tower {
    ($tower:ident, $base:ty) => {
        impl ProofEncodingField for $tower<$base> {
            fn proof_encoding() -> ProofFieldEncoding {
                encoding_for_extension::<$tower<$base>, $base>()
            }
        }
    };
}

impl_proof_encoding_trinomial_tower!(TrinomialTower8, Fp257);
impl_proof_encoding_trinomial_tower!(TrinomialTower8, Fp65537);
impl_proof_encoding_trinomial_tower!(TrinomialTower16, Fp257);
impl_proof_encoding_trinomial_tower!(TrinomialTower16, Fp65537);

pub fn field_elements_note<F: Field>(count: usize) -> String {
    format!(
        "{count} tower elems × {} B ({} bits each)",
        F::N_BYTES,
        F::N_BYTES * 8
    )
}

pub fn univariate_round_note<F: Field>(coeffs: usize) -> String {
    let degree = coeffs.saturating_sub(1);
    format!(
        "degree-{degree} univariate, {coeffs} coeffs × {} tower B",
        F::N_BYTES
    )
}

pub fn sumcheck_round_msgs_breakdown<F: Field>(
    name: &str,
    round_msgs: &[Vec<F>],
) -> ProofSizeComponent {
    let payload_bytes: usize = round_msgs
        .iter()
        .map(|msg| msg.len() * F::N_BYTES)
        .sum();
    let encoded_bytes = crate::core::proof_bytes::serialized_len(|out| {
        write_field_matrix(out, round_msgs);
    });
    let prefix_bytes = encoded_bytes.saturating_sub(payload_bytes);

    let mut children = Vec::new();
    if prefix_bytes > 0 {
        children.push(
            ProofSizeComponent::leaf("length_prefixes", prefix_bytes).with_note(format!(
                "u32 row count + u32 per-round coeff count ({} B)",
                format_bytes(prefix_bytes)
            )),
        );
    }

    for (i, msg) in round_msgs.iter().enumerate() {
        children.push(
            ProofSizeComponent::leaf(format!("round {i}"), msg.len() * F::N_BYTES)
                .with_note(univariate_round_note::<F>(msg.len())),
        );
    }

    ProofSizeComponent::nested(
        format!("{name} ({} rounds)", round_msgs.len()),
        children,
    )
    .with_note(format!(
        "sumcheck round univariates over {}",
        display_type_name(field_type_name::<F>())
    ))
}

pub fn field_elements_breakdown<F: Field>(name: &str, count: usize) -> ProofSizeComponent {
    ProofSizeComponent::leaf(name, count * F::N_BYTES).with_note(field_elements_note::<F>(count))
}

pub fn field_slice_breakdown<F: Field>(name: &str, slice: &[F]) -> ProofSizeComponent {
    let payload = slice.len() * F::N_BYTES;
    let encoded = crate::core::proof_bytes::serialized_len(|out| write_field_slice(out, slice));
    let mut children = vec![ProofSizeComponent::leaf(
        "elements",
        payload,
    )
    .with_note(field_elements_note::<F>(slice.len()))];
    if encoded > payload {
        children.insert(
            0,
            ProofSizeComponent::leaf("length_prefix", encoded - payload)
                .with_note("u32 element count (4 B)".to_string()),
        );
    }
    ProofSizeComponent::nested(format!("{name} ({} elements)", slice.len()), children)
}

pub fn field_matrix_breakdown<F: Field>(name: &str, rows: &[Vec<F>]) -> ProofSizeComponent {
    if rows.is_empty() {
        return ProofSizeComponent::leaf(format!("{name} (0 rows)"), 4)
            .with_note("empty matrix, u32 row count only (4 B)");
    }
    sumcheck_round_msgs_breakdown::<F>(name, rows)
}

pub fn merkle_inclusion_breakdown<MT: MerkleTree>(
    name: &str,
    proof: &MultiInclusionProof<MT>,
) -> ProofSizeComponent {
    let probe = MT::digest_from_bytes(&[0u8; 32]);
    let digest_bytes = MT::digest_to_bytes(&probe).len();
    let leaf_payload: usize = proof.leaves.values().map(|leaf| leaf.len()).sum();
    let leaf_indices_bytes = proof.leaves.len() * 4;
    let leaf_length_prefixes = proof.leaves.len() * 4;

    let children = vec![
        ProofSizeComponent::leaf(
            "root flag + digest",
            if proof.root.is_some() {
                1 + digest_bytes
            } else {
                1
            },
        )
        .with_note(if proof.root.is_some() {
            format!("1 B flag + {digest_bytes} B Merkle digest")
        } else {
            "root omitted (reused from transcript)".to_string()
        }),
        ProofSizeComponent::leaf(
            "sibling digests",
            4 + proof.digests.len() * (4 + digest_bytes),
        )
        .with_note(format!(
            "{} auth nodes × (4 B index + {digest_bytes} B digest)",
            proof.digests.len()
        )),
        ProofSizeComponent::leaf(
            "opened leaves",
            4 + leaf_indices_bytes + leaf_length_prefixes + leaf_payload,
        )
        .with_note(format!(
            "{} leaves, {} B raw payload (+ u32 index/length prefixes)",
            proof.leaves.len(),
            format_bytes(leaf_payload)
        )),
        ProofSizeComponent::leaf(
            "level_sizes",
            4 + proof.level_sizes.len() * 4,
        )
        .with_note(format!(
            "{} tree levels of geometry metadata ({} B each)",
            proof.level_sizes.len(),
            4
        )),
    ];

    ProofSizeComponent::nested(name, children).with_note(format!(
        "Merkle digest = {digest_bytes} B; {} sibling paths",
        proof.digests.len()
    ))
}

pub fn proof_component(name: impl Into<String>, proof: &impl ProofBytes) -> ProofSizeComponent {
    ProofSizeComponent::leaf(name, proof.proof_size_bytes())
}

pub fn proof_component_with_breakdown(
    name: impl Into<String>,
    proof: &impl Proof,
) -> ProofSizeComponent {
    let name = name.into();
    ProofSizeComponent::nested(name, proof.proof_size_breakdown())
}

/// Canonical proof interface: compact serialization, deserialization, and size accounting.
pub trait Proof: ProofBytes {
    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error>
    where
        Self: Sized;

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent>;

    fn proof_field_encoding(&self) -> Option<ProofFieldEncoding> {
        None
    }

    fn proof_size_report(&self) -> ProofSizeReport {
        ProofSizeReport {
            field_encoding: self.proof_field_encoding(),
            protocol_params: Vec::new(),
            total_bytes: ProofBytes::proof_size_bytes(self),
            components: self.proof_size_breakdown(),
        }
    }

    fn serialize(&self) -> Vec<u8> {
        ProofBytes::to_proof_bytes(self)
    }

    fn deserialize(bytes: &[u8]) -> Result<Self, Error>
    where
        Self: Sized,
    {
        let mut reader = ProofReader::new(bytes);
        let proof = Self::read_from(&mut reader)?;
        reader.finish()?;
        Ok(proof)
    }

    fn print_proof_size_breakdown(&self) {
        print_proof_size_report(&self.proof_size_report());
    }
}

pub fn print_proof_size_breakdown(components: &[ProofSizeComponent], total_bytes: usize) {
    print_proof_size_report(&ProofSizeReport {
        field_encoding: None,
        protocol_params: Vec::new(),
        total_bytes,
        components: components.to_vec(),
    });
}

pub fn print_proof_size_report(report: &ProofSizeReport) {
    const WIDTH: usize = 78;

    println!("┌{}┐", "─".repeat(WIDTH - 2));
    println!("│ {:<WIDTH$} │", "Proof size breakdown", WIDTH = WIDTH - 4);
    println!("├{}┤", "─".repeat(WIDTH - 2));

    if let Some(enc) = &report.field_encoding {
        println!(
            "│ {:<18} {:<28} {:>22} │",
            "Tower element:",
            truncate(&enc.tower_type, 28),
            format_size(enc.tower_bytes)
        );
        if enc.ext_degree > 1 {
            println!(
                "│ {:<18} {:<28} {:>22} │",
                "Extension degree:",
                truncate(&format!("{} (= 2^{})", enc.ext_degree, enc.log_ext_degree), 28),
                String::new()
            );
        } else {
            println!(
                "│ {:<18} {:<28} {:>22} │",
                "Extension degree:",
                "1 (base field)",
                String::new()
            );
        }
        println!(
            "│ {:<18} {:<28} {:>22} │",
            "Base field:",
            truncate(&enc.base_field_type, 28),
            format_size(enc.base_field_bytes)
        );
    }

    if !report.protocol_params.is_empty() {
        if report.field_encoding.is_some() {
            println!("├{}┤", "─".repeat(WIDTH - 2));
        }
        println!(
            "│ {:<WIDTH$} │",
            "Protocol parameters",
            WIDTH = WIDTH - 4
        );
        for param in &report.protocol_params {
            println!(
                "│ {:<18} {:<57} │",
                truncate(&param.label, 18),
                truncate(&param.value, 57)
            );
        }
    }

    if report.field_encoding.is_some() || !report.protocol_params.is_empty() {
        println!("├{}┤", "─".repeat(WIDTH - 2));
    }

    println!(
        "│ {:<18} {:>50} │",
        "Total proof:",
        format!("{} B", format_bytes(report.total_bytes))
    );
    println!("└{}┘", "─".repeat(WIDTH - 2));
    println!();
    println!(
        "Units: B = bytes on the wire; bits = bits per encoded field element; Share = % of total proof size"
    );
    println!();
    println!(
        "{:<42} {:>12} {:>8}  {}",
        "Component", "Bytes (B)", "Share (%)", "Details"
    );
    println!("{}", "─".repeat(WIDTH));

    for component in &report.components {
        print_component(component, report.total_bytes, 0);
    }
    println!();
}

fn print_component(component: &ProofSizeComponent, total_bytes: usize, depth: usize) {
    let indent = "  ".repeat(depth);
    let name = format!("{indent}{}", component.name);
    let pct = if total_bytes == 0 {
        0.0
    } else {
        100.0 * component.bytes as f64 / total_bytes as f64
    };
    let note = component.note.as_deref().unwrap_or("");
    println!(
        "{:<42} {:>12} {:>7.1}%  {}",
        truncate(&name, 42),
        format_bytes(component.bytes),
        pct,
        note
    );
    for child in &component.children {
        print_component(child, total_bytes, depth + 1);
    }
}

fn format_bytes(bytes: usize) -> String {
    let s = bytes.to_string();
    let mut out = String::new();
    for (i, ch) in s.chars().rev().enumerate() {
        if i > 0 && i % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

fn format_size(bytes: usize) -> String {
    format!("{} B ({} bits)", format_bytes(bytes), bytes * 8)
}

fn truncate(s: &str, max: usize) -> String {
    if s.len() <= max {
        s.to_string()
    } else if max <= 1 {
        "…".to_string()
    } else {
        format!("{}…", &s[..max - 1])
    }
}

#[macro_export]
macro_rules! impl_proof_field_encoding {
    ($field:ty) => {
        fn proof_field_encoding(&self) -> Option<$crate::core::proof::ProofFieldEncoding> {
            Some(<$field as $crate::core::proof::ProofEncodingField>::proof_encoding())
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::fermat::Fp257;
    use crate::field::trinomial_tower::TrinomialTower16;
    use crate::iopp::merkle_tree::{MerkleTree, MerkleTreeKeccak};

    #[derive(Clone)]
    struct DummyProof {
        x: Fp257,
    }

    impl ProofBytes for DummyProof {
        fn write_proof(&self, out: &mut Vec<u8>) {
            crate::core::proof_bytes::write_field(out, self.x);
        }
    }

    impl Proof for DummyProof {
        crate::impl_proof_field_encoding!(Fp257);

        fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
            Ok(Self {
                x: reader.read_field()?,
            })
        }

        fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
            vec![field_elements_breakdown::<Fp257>("x", 1)]
        }
    }

    #[test]
    fn proof_round_trip_and_breakdown() {
        let proof = DummyProof { x: Fp257::from(42) };
        let bytes = proof.serialize();
        let decoded = DummyProof::deserialize(&bytes).unwrap();
        assert_eq!(decoded.x, proof.x);
        assert_eq!(ProofBytes::proof_size_bytes(&proof), bytes.len());
        proof.print_proof_size_breakdown();
        let _ = MerkleTreeKeccak::digest_from_bytes(&[0u8; 32]);
    }

    #[test]
    fn extension_encoding_reports_base_field() {
        let enc = encoding_for_extension::<TrinomialTower16<Fp257>, Fp257>();
        assert_eq!(enc.tower_bytes, TrinomialTower16::<Fp257>::N_BYTES);
        assert_eq!(enc.ext_degree, 16);
        assert_eq!(enc.log_ext_degree, 4);
        assert_eq!(enc.base_field_bytes, Fp257::N_BYTES);
    }

    #[test]
    fn sumcheck_breakdown_includes_degrees() {
        let round_msgs = vec![vec![Fp257::ZERO; 5]; 3];
        let component = sumcheck_round_msgs_breakdown::<Fp257>("round_msgs", &round_msgs);
        assert_eq!(component.children.len(), 4);
        assert!(component.children[1].note.as_ref().unwrap().contains("degree-4"));
    }
}
