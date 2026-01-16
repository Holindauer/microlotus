#!/bin/bash

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

for EXTENSION_FIELD in univariate tower; do
    for LOG_RING_DEGREE in 6 7 8 9 10 11 12 13 14 15 16; do
        ./../../target/release/examples/ring_iop --extension-field $EXTENSION_FIELD --log-ring-degree $LOG_RING_DEGREE
    done
    echo
done 