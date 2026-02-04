#!/bin/bash

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

for BATCHING_STRATEGY in batch_open multi_open; do 
    for SHOUT_D in 2 7; do
        ./../../target/release/examples/ring_mul_f_circulant_snark \
        --pcs fri_binius --pcs-batching-strategy $BATCHING_STRATEGY \
        --shout-d $SHOUT_D \
        --proof-file ring_mul_f_circulant_snark_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}.bin 
    done
done 


for BATCHING_STRATEGY in batch_open multi_open; do 
    for SHOUT_D in 2 3 4 6; do
        ./../../target/release/examples/ring_mul_ntt_snark \
        --pcs fri_binius --pcs-batching-strategy $BATCHING_STRATEGY \
        --shout-d $SHOUT_D \
        --proof-file ring_mul_ntt_snark_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}.bin 
    done
done 

echo
ls -lh *.bin 