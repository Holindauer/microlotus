#!/bin/bash

LOWER_LOG_N=8
UPPER_LOG_N=28

# compile single threaded examples w/ native architecture optimizations
RUSTFLAGS="-C target-cpu=native" cargo build --release --examples 

# ! fri-binius w/ warmup runs...
for i in {0..10}; do
    ./../../target/release/examples/fri_binius --log-n 8 --proof-file warmup.bin > /dev/null 2>&1
done
echo
echo "fri-binius" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/fri_binius \
    --log-n $i \
    --proof-file fri_binius_logn_$i.bin
done

# print proof files sizes and delete them (lower storage)
echo
ls -lh *.bin
# rm -f *.bin

# ! basefold w/ warmup runs...
for i in {0..10}; do
    ./../../target/release/examples/basefold --log-n 8 --proof-file warmup.bin > /dev/null 2>&1
done
echo
echo "basefold" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/basefold \
    --log-n $i \
    --proof-file basefold_logn_$i.bin
done

# print proof files sizes and delete them (lower storage)
echo
ls -lh *.bin
# rm -f *.bin

# ! packed sumcheck w/ warmup runs...
for i in {0..10}; do
    ./../../target/release/examples/packed_sumcheck  --unpacked-log-n 8 > /dev/null 2>&1
done
echo
echo "packed sumcheck, univariate extension (only supported field)" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/packed_sumcheck --unpacked-log-n $i 
done


# ! bivariate mlecheck w/ fermat tower, high to low
for i in {0..10}; do
    ./../../target/release/examples/bivariate_mlecheck  --log-n 8 --field fermat_tower > /dev/null 2>&1
done
echo
echo "bivariate mlecheck" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field fermat_tower \
    --fold-direction high_to_low
done

# ! bivariate mlecheck w/ univariate extension high to low
for i in {0..10}; do
    ./../../target/release/examples/bivariate_mlecheck  --log-n 8 --field univariate_extension > /dev/null 2>&1
done
echo
echo "bivariate mlecheck w/ univariate extension" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field univariate_extension \
    --fold-direction high_to_low
done

# ! bivariate mlecheck w/ fermat tower, low to high
for i in {0..10}; do
    ./../../target/release/examples/bivariate_mlecheck  --log-n 8 --field fermat_tower --fold-direction low_to_high > /dev/null 2>&1
done
echo
echo "bivariate mlecheck low to high" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field fermat_tower \
    --fold-direction low_to_high
done

# ! bivariate mlecheck w/ univariate extension low to high
for i in {0..10}; do
    ./../../target/release/examples/bivariate_mlecheck  --log-n 8 --field univariate_extension > /dev/null 2>&1
done
echo
echo "bivariate mlecheck w/ univariate extension low to high" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field univariate_extension \
    --fold-direction low_to_high
done

# # ! zerocheck w/ basefold, + warmup runs...
# for i in {0..10}; do
#     ./../../target/release/examples/zerocheck  --n-vars 8 > /dev/null 2>&1
# done
# echo
# echo "zerocheck w/ basefold" 
# echo 
# for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
#     ./../../target/release/examples/zerocheck \
#     --n-vars $i 
# done

# # print proof files sizes and delete them (lower storage)
# echo
# echo "interleaved zerocheck fri" 
# echo 
# for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
#     ./../../target/release/examples/interleaved_zerocheck_fri \
#     --n-vars $i 
# done

# # print proof files sizes and delete them (lower storage)
# echo
# ls -lh *.bin
# rm -f *.bin

# # ! interleaved zerocheck fri, + warmup runs...
# for i in {0..10}; do
#     ./../../target/release/examples/interleaved_zerocheck_fri  --n-vars 8 > /dev/null 2>&1
# done
# echo
# echo "interleaved zerocheck fri" 
# echo 
# for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
#     ./../../target/release/examples/interleaved_zerocheck_fri \
#     --n-vars $i 
# done

# # print proof files sizes and delete them (lower storage)
# echo
# echo "zerocheck w/ basefold" 
# echo 
# for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
#     ./../../target/release/examples/zerocheck \
#     --n-vars $i 
# done

# # print proof files sizes and delete them (lower storage)
# echo
# ls -lh *.bin
# rm -f *.bin

# ! speedy spartan, fri binius, batch open, + warmup runs...
for i in {0..10}; do
    ./../../target/release/examples/snark_example_circuit > /dev/null 2>&1
done
echo
echo "snark" 
echo 

# because of the complexity of setting parameters for different size circuits, these willjust be hardcoded for the sizes of interest

# speedy spartan, batch open, fri binius

# ./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 4

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 5

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 3
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 6

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 7

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 1
# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy batch_open --shout-d 8

echo

# print proof files sizes and delete them (lower storage)
ls -lh *.bin
# rm -f *.bin


# speedy spartan, multi open, fri binius

# ./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 4

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 5

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 3
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 6

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 7

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 1
# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs fri_binius --pcs-batching-strategy multi_open --shout-d 8

# print proof files sizes and delete them (lower storage)
ls -lh *.bin
# rm -f *.bin




# speedy spartan, batch open, bas``efold

# ./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs basefold --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs basefold --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs basefold --pcs-batching-strategy batch_open --shout-d 4

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs basefold --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs basefold --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs basefold --pcs-batching-strategy batch_open --shout-d 5

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy batch_open --shout-d 3
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy batch_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy batch_open --shout-d 6

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs basefold --pcs-batching-strategy batch_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs basefold --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs basefold --pcs-batching-strategy batch_open --shout-d 7

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy batch_open --shout-d 1
# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy batch_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy batch_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy batch_open --shout-d 8

echo

# print proof files sizes and delete them (lower storage)
ls -lh *.bin
# rm -f *.bin


# speedy spartan, multi open, basefold

# ./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs basefold --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs basefold --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 8 --pcs basefold --pcs-batching-strategy multi_open --shout-d 4

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs basefold --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs basefold --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 10 --pcs basefold --pcs-batching-strategy multi_open --shout-d 5

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy multi_open --shout-d 3
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy multi_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 12 --pcs basefold --pcs-batching-strategy multi_open --shout-d 6

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs basefold --pcs-batching-strategy multi_open --shout-d 1
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs basefold --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 14 --pcs basefold --pcs-batching-strategy multi_open --shout-d 7

echo

# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy multi_open --shout-d 1
# ./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy multi_open --shout-d 2
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy multi_open --shout-d 4
./../../target/release/examples/snark_example_circuit --log-n-gates 16 --pcs basefold --pcs-batching-strategy multi_open --shout-d 8

# print proof files sizes and delete them (lower storage)
ls -lh *.bin
# rm -f *.bin
