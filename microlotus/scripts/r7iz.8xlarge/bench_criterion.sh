#!/bin/bash

# to run this in the background, run:  nohup bash ./bench.sh &

# single threaded benchmarks

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench packed_sumcheck --message-format=json \
> packed_sumcheck_single_threaded_r7iz.8xlarge.jsonl 2> packed_sumcheck_single_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench bivariate_mlecheck --message-format=json \
> bivariate_mlecheck_single_threaded_r7iz.8xlarge.jsonl 2> bivariate_mlecheck_single_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench interleaved_zerocheck_fri --message-format=json \
> interleaved_zerocheck_fri_single_threaded_r7iz.8xlarge.jsonl 2> interleaved_zerocheck_fri_single_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench zerocheck_basefold --message-format=json \
> zerocheck_basefold_single_threaded_r7iz.8xlarge.jsonl 2> zerocheck_basefold_single_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench snark --message-format=json \
> snark_single_threaded_r7iz.8xlarge.jsonl 2> snark_single_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench pcs --message-format=json \
> pcs_single_threaded_r7iz.8xlarge.jsonl 2> pcs_single_threaded_r7iz.8xlarge.txt


# multi threaded benchmarks

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench packed_sumcheck --features parallel --message-format=json \
> packed_sumcheck_multi_threaded_r7iz.8xlarge.jsonl 2> packed_sumcheck_multi_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench bivariate_mlecheck --features parallel --message-format=json \
> bivariate_mlecheck_multi_threaded_r7iz.8xlarge.jsonl 2> bivariate_mlecheck_multi_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench interleaved_zerocheck_fri --features parallel --message-format=json \
> interleaved_zerocheck_fri_multi_threaded_r7iz.8xlarge.jsonl 2> interleaved_zerocheck_fri_multi_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench zerocheck_basefold --features parallel --message-format=json \
> zerocheck_basefold_multi_threaded_r7iz.8xlarge.jsonl 2> zerocheck_basefold_multi_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench snark --features parallel --message-format=json \
> snark_multi_threaded_r7iz.8xlarge.jsonl 2> snark_multi_threaded_r7iz.8xlarge.txt

RUSTFLAGS="-C target-cpu=native" \
cargo criterion --bench pcs --features parallel --message-format=json \
> pcs_multi_threaded_r7iz.8xlarge.jsonl 2> pcs_multi_threaded_r7iz.8xlarge.txt