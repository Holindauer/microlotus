#!/bin/bash


LOWER_ORACLE_SKIP=1
UPPER_ORACLE_SKIP=4

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 


for ORACLE_SKIP in $(seq $LOWER_ORACLE_SKIP $UPPER_ORACLE_SKIP); do
    for BATCHING_STRATEGY in batch_open multi_open; do 
        for PCS in fri_binius basefold; do
            
            # ! 2^8 gates
            for SHOUT_D in 2 4; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 8 
            done

            # ! 2^9 gates
            for SHOUT_D in 3; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 9
            done

            # ! 2^10 gates
            for SHOUT_D in 2 5; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 10
            done

            # ! 2^12 gates
            for SHOUT_D in 2 3 4 6; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 12
            done

            # ! 2^14 gates
            for SHOUT_D in 2 7; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 14
            done

            # ! 2^15 gates
            for SHOUT_D in 3 5; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 15
            done

            # ! 2^16 gates
            for SHOUT_D in 2 4 8; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 16
            done

            # ! 2^18 gates
            for SHOUT_D in 2 3 6; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 18
            done

            # ! 2^20 gates
            for SHOUT_D in 2 4 5 10; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 20
            done

            # ! 2^22 gates
            for SHOUT_D in 2 11; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 22
            done

            # ! 2^24 gates
            for SHOUT_D in 2 4 8 12; do
                ./../target/release/examples/snark_example_circuit \
                --oracle-skip-arity $ORACLE_SKIP --pcs $PCS --pcs-batching-strategy $BATCHING_STRATEGY --shout-d $SHOUT_D \
                --proof-file snark_logn_8_oracle_skip_${ORACLE_SKIP}_pcs_${PCS}_batch_strat_${BATCHING_STRATEGY}_shout_${SHOUT_D}_2.bin \
                --log-n-gates 24
            done
        done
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