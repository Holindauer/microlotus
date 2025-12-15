#!/bin/bash

# curl -LO https://get.perfetto.dev/traceconv
# chmod +x traceconv

# single threaded benchmarks

# invariant parameters for benchmark collection
INV_LOG_RATE=1
NUM_FRI_QUERIES=10

RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 




# a few warmup runs...
for i in {0..10}; do
    PERFETTO_TRACE_FILE_PATH=warmup.perfetto-trace ./../../target/release/examples/fri_binius --log-n 8 --inv-log-rate $INV_LOG_RATE --num-fri-queries $NUM_FRI_QUERIES --proof-file warmup.bin 
done
rm warmup.perfetto-trace warmup.bin

echo
echo "basefold fri-binius" 
echo 

for i in {8..28}; do
    echo "benchmarking log_n = $i"

    PERFETTO_TRACE_FILE_PATH=basefold_logn_$i.perfetto-trace \
    ./../../target/release/examples/basefold \
    --log-n $i \
    --inv-log-rate $INV_LOG_RATE \
    --num-fri-queries $NUM_FRI_QUERIES \
    --proof-file basefold_logn_$i.bin
    
done







# a few warmup runs...
for i in {0..10}; do
    PERFETTO_TRACE_FILE_PATH=warmup.perfetto-trace ./../../target/release/examples/basefold --log-n 8 --inv-log-rate $INV_LOG_RATE --num-fri-queries $NUM_FRI_QUERIES --proof-file warmup.bin 
done
rm warmup.perfetto-trace warmup.bin

echo
echo "basefold benchmark" 
echo 

for i in {8..28}; do
    echo "benchmarking log_n = $i"

    PERFETTO_TRACE_FILE_PATH=basefold_logn_$i.perfetto-trace \
    ./../../target/release/examples/basefold \
    --log-n $i \
    --inv-log-rate $INV_LOG_RATE \
    --num-fri-queries $NUM_FRI_QUERIES \
    --proof-file basefold_logn_$i.bin
    
done



# multi threaded


    # basefold
    # bivariate_mlecheck
    # fri_binius
    # interleaved_sumcheck_fri_linear
    # interleaved_zerocheck_fri
    # interleaved_zerocheck_fri_multilinear
    # multi_open
    # packed_sumcheck
    # snark_example_circuit
    # swifft_snark
    # zerocheck