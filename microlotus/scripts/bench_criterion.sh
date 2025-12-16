#!/bin/bash

# run all benchmarks, collecting results into .jsonl files
RUSTFLAGS="-C target-cpu=native" cargo criterion --bench packed_sumcheck --message-format=json > packed_sumcheck.jsonl
RUSTFLAGS="-C target-cpu=native" cargo criterion --bench bivariate_mlecheck --message-format=json > bivariate_mlecheck.jsonl
RUSTFLAGS="-C target-cpu=native" cargo criterion --bench interleaved_zerocheck_fri --message-format=json > interleaved_zerocheck_fri.jsonl
RUSTFLAGS="-C target-cpu=native" cargo criterion --bench zerocheck_basefold --message-format=json > zerocheck_basefold.jsonl
RUSTFLAGS="-C target-cpu=native" cargo criterion --bench pcs --message-format=json > pcs.jsonl
RUSTFLAGS="-C target-cpu=native" cargo criterion --bench snark --message-format=json > snark.jsonl
