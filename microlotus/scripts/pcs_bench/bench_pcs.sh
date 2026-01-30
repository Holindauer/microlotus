#!/bin/bash

LOWER_LOG_N=8
UPPER_LOG_N=28

LOWER_ORACLE_SKIP_ARITY=1
UPPER_ORACLE_SKIP_ARITY=4

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

echo
echo "fri-binius" 
echo 
for ORACLE_SKIP_ARITY in $(seq $LOWER_ORACLE_SKIP_ARITY $UPPER_ORACLE_SKIP_ARITY); do
    for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
        ./../target/release/examples/fri_binius \
        --log-n $i \
        --proof-file fri_binius_logn_${i}_oracle_skip_${ORACLE_SKIP_ARITY}.bin \
        --oracle-skip-arity $ORACLE_SKIP_ARITY
    done
done

echo
echo "basefold" 
echo 
for ORACLE_SKIP_ARITY in $(seq $LOWER_ORACLE_SKIP_ARITY $UPPER_ORACLE_SKIP_ARITY); do
    for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
        ./../target/release/examples/basefold \
        --log-n $i \
        --proof-file basefold_logn_${i}_oracle_skip_${ORACLE_SKIP_ARITY}.bin \
        --oracle-skip-arity $ORACLE_SKIP_ARITY
    done
done

echo
./zipper.sh

# print proof files sizes and delete them (lower storage)
echo
ls -lh *.bin 

echo
ls -lh *.zip
rm -f *.bin *.zip