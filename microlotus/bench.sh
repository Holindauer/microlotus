# cargo criterion --bench pcs --message-format=json > pcs_criterion.jsonl
# cargo criterion --bench packed_sumcheck --message-format=json > packed_sumcheck_criterion.jsonl
# cargo criterion --bench bivariate_mlecheck --message-format=json > bivariate_mlecheck_criterion.jsonl
# cargo criterion --bench snark --message-format=json > snark_criterion.jsonl
# cargo criterion --bench interleaved_zerocheck_fri --message-format=json > interleaved_zerocheck_fri_criterion.jsonl
# cargo criterion --bench zerocheck_basefold --message-format=json > zerocheck_basefold_criterion.jsonl

cargo criterion --bench packed_sumcheck --message-format=json >> criterion.jsonl
cargo criterion --bench bivariate_mlecheck --message-format=json >> criterion.jsonl
cargo criterion --bench zerocheck_basefold --message-format=json >> criterion.jsonl
cargo criterion --bench interleaved_zerocheck_fri --message-format=json >> criterion.jsonl
cargo criterion --bench pcs --message-format=json > criterion.jsonl
cargo criterion --bench snark --message-format=json >> criterion.jsonl
