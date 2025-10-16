export LOG_N=16
export INV_LOG_RATE=1
export NUM_FRI_QUERIES=10
export SINGLE_THREADED=true
export PROFILE=false

# build examples w/ toggling for multi-threading and perfetto profiling
if [ "$SINGLE_THREADED" = "true" ]; then
    if [ "$PROFILE" = "true" ]; then
        RUSTFLAGS="-C target-cpu=native" cargo build --release --examples --features "profile"
    else
        RUSTFLAGS="-C target-cpu=native" cargo build --release --examples
    fi  
else 
    if [ "$PROFILE" = "true" ]; then
        RUSTFLAGS="-C target-cpu=native" cargo build --release --examples --features "parallel,profile"
    else
        RUSTFLAGS="-C target-cpu=native" cargo build --release --examples --features "parallel"
    fi
fi

# standalone basefold pcs
PERFETTO_TRACE_FILE_PATH=basefold_pcs.perfetto-trace ../target/release/examples/basefold \
    --log-n $LOG_N \
    --inv-log-rate $INV_LOG_RATE \
    --num-fri-queries $NUM_FRI_QUERIES \
    --proof-file basefold_pcs.bin

# standalone ring switched basefold pcs
PERFETTO_TRACE_FILE_PATH=ring_switch_pcs.perfetto-trace ../target/release/examples/pcs \
    --log-n $LOG_N \
    --inv-log-rate $INV_LOG_RATE \
    --num-fri-queries $NUM_FRI_QUERIES \
    --proof-file ring_switch_pcs.bin

# zerocheck w/ 3 basefold proofs for reduction
PERFETTO_TRACE_FILE_PATH=zerocheck_basefold.perfetto-trace ../target/release/examples/zerocheck_basefold \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file zerocheck_basefold.bin

# zerocheck w/ 3 ring switched basefold proofs for reduction
PERFETTO_TRACE_FILE_PATH=zerocheck_ring_switch_pcs.perfetto-trace ../target/release/examples/zerocheck_ring_switch_pcs \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file zerocheck_ring_switch_pcs.bin

# interleaved zerocheck fri (no packing)
PERFETTO_TRACE_FILE_PATH=interleaved_zerocheck_fri.perfetto-trace ../target/release/examples/interleaved_zerocheck_fri \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file interleaved_zerocheck_fri.bin

# interleaved zerocheck fri (multilinear packing)
PERFETTO_TRACE_FILE_PATH=interleaved_zerocheck_fri_multilinear.perfetto-trace ../target/release/examples/interleaved_zerocheck_fri_multilinear \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file interleaved_zerocheck_fri_multilinear.bin

# interleaved sumcheck fri linear (linear packing)
PERFETTO_TRACE_FILE_PATH=interleaved_sumcheck_fri_linear.perfetto-trace ../target/release/examples/interleaved_sumcheck_fri_linear \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file interleaved_sumcheck_fri_linear.bin

# interleaved zerocheck fri quadratic (quadratic packing)
PERFETTO_TRACE_FILE_PATH=interleaved_zerocheck_fri_quadratic.perfetto-trace ../target/release/examples/interleaved_zerocheck_fri_quadratic \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file interleaved_zerocheck_fri_quadratic.bin

# interleaved zerocheck fri quadratic (quadratic packing)
PERFETTO_TRACE_FILE_PATH=speedy_spartan_basefold.perfetto-trace ../target/release/examples/speedy_spartan \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file speedy_spartan_basefold.bin

ls -lh *.bin

rm *.bin *.perfetto-trace
# rm *.bin