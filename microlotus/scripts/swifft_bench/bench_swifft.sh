#!/bin/bash

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

for BATCHING_STRATEGY in batch_open multi_open; do 
    for PCS in fri_binius basefold; do

        # padded swifft circuit is ~ 2^15 gates
        for SHOUT_D in 3 5; do
            ./../../target/release/examples/swifft_snark \
            --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY \
            --shout-d $SHOUT_D \
            --proof-file snark_swifft_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}.bin 
        done
    done
done 

echo
./zipper.sh

# print proof files sizes 
echo
ls -lh *.bin 
echo
ls -lh *.zip

# rm -f *.bin *.zip