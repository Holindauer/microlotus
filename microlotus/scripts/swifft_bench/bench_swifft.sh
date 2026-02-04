#!/bin/bash

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

for BATCHING_STRATEGY in batch_open multi_open; do 
    # padded swifft circuit is ~ 2^15 gates
    for SHOUT_D in 3 5; do
        ./../../target/release/examples/swifft_snark \
        --pcs microlotus --pcs-batching-strategy $BATCHING_STRATEGY \
        --shout-d $SHOUT_D \
        --proof-file snark_swifft_pcs_microlotus_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}.bin 
    done
done 

echo
ls -lh *.bin 