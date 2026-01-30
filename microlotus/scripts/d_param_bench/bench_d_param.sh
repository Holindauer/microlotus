#!/bin/bash

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

for BATCHING_STRATEGY in batch_open multi_open; do 
    for PCS in fri_binius basefold; do
             
        # ! 2^16 gates
        for SHOUT_D in 1 2 3 4 6; do
            ./../../target/release/examples/snark_example_circuit \
            --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
            --proof-file snark_logn_16_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}.bin \
            --log-n-gates 12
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