LOG_N=""
INV_LOG_RATE=""
NUM_FRI_QUERIES=""
MULTI_THREADED=""
PROFILE=""

# Parse cli args
for arg in "$@"; do
    case "$arg" in
        --log-n=*)           LOG_N="${arg#*=}" ;;
        --inv-log-rate=*)    INV_LOG_RATE="${arg#*=}" ;;
        --num-fri-queries=*) NUM_FRI_QUERIES="${arg#*=}" ;;
        --multi-threaded=*)  MULTI_THREADED="${arg#*=}" ;;
        --profile=*)         PROFILE="${arg#*=}" ;;
        *) echo "Unknown option: $arg"; exit 1 ;;
    esac
done

# check all params are set
if [[ -z "$LOG_N" || -z "$INV_LOG_RATE" || -z "$NUM_FRI_QUERIES" || -z "$MULTI_THREADED" || -z "$PROFILE" ]]; then
    echo "Error: All parameters are required" && exit 1
fi

export LOG_N
export INV_LOG_RATE
export NUM_FRI_QUERIES
export MULTI_THREADED
export PROFILE

# build examples w/ toggling for multi-threading and perfetto profiling
if [ "$MULTI_THREADED" = "false" ]; then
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

# speedy spartan basefold
PERFETTO_TRACE_FILE_PATH=speedy_spartan_basefold.perfetto-trace ../target/release/examples/speedy_spartan \
    --n-vars $LOG_N \
    --num-fri-queries $NUM_FRI_QUERIES \
    --inv-log-rate $INV_LOG_RATE \
    --proof-file speedy_spartan_basefold.bin

ls -lh *.bin
rm -f *.bin *.perfetto-trace .last_perfetto_trace_file_path