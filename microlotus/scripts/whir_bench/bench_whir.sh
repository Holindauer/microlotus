
#!/bin/bash

# this script is meant to benchmark the performance of whir in pcs mode w/ 
# code rate 1/2 across different n-vars and fold arities. 
#
# put this script in the project root of whir to run

LOWER_LOG_N=8
UPPER_LOG_N=28

LOWER_FOLD_ARITY=1
UPPER_FOLD_ARITY=4

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 cargo build --release 

for FOLD_ARITY in $(seq $LOWER_FOLD_ARITY $UPPER_FOLD_ARITY); do

    echo 
    echo "FOLD_ARITY: $FOLD_ARITY"
    echo 

    for NUM_VARIABLES in $(seq $LOWER_LOG_N $UPPER_LOG_N); do

        echo 
        echo "NUM_VARIABLES: $NUM_VARIABLES"
        echo 

        # single threaded
        RAYON_NUM_THREADS=1 ./target/release/main \
        --rate 1 \
        --fold $FOLD_ARITY \
        --num-variables $NUM_VARIABLES \
        --hash Keccak \
        --type PCS
    done
done

echo
ls -lh *.bin 