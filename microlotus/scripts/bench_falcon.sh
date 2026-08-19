#!/bin/bash

LOWER_LOG_NUM_SIGNATURES=4    # 16
UPPER_LOG_NUM_SIGNATURES=18   # 262144

run_sweep() {
    for LOG_N in $(seq $LOWER_LOG_NUM_SIGNATURES $UPPER_LOG_NUM_SIGNATURES); do
        N=$((1 << LOG_N))
        ./../target/release/examples/multisig --num-signatures $N
    done
}

export RUSTFLAGS="-C target-cpu=native"

echo
echo "falcon aggregation single threaded"
echo
cargo build --release --example multisig
run_sweep

echo
echo "falcon aggregation multi threaded"
echo
cargo build --release --example multisig --features parallel
run_sweep
