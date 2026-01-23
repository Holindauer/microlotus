#!/bin/bash

# benchmark script for brakedown
# requires nightly rust

# RAYON_NUM_THREADS=1 cargo +nightly bench -p lcpc-brakedown-pc --features bench commit
# RAYON_NUM_THREADS=1 cargo +nightly bench -p lcpc-brakedown-pc --features bench prove
# RAYON_NUM_THREADS=1 cargo +nightly bench -p lcpc-brakedown-pc --features bench verify


#!/bin/bash

LOWER_LOG_N=8
UPPER_LOG_N=28

for FIELD in ft127 ft255; do 
    for LOG_N in $(seq $LOWER_LOG_N $UPPER_LOG_N); do

        echo
        
        RUSTFLAGS="-C target-cpu=native -A warnings" RAYON_NUM_THREADS=1 cargo run --release --bin bench -- --log-n $LOG_N --field $FIELD

        echo
    done
done