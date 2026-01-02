#!/bin/bash

LOWER_LOG_N=8
UPPER_LOG_N=28

echo
echo "packed sumcheck, univariate extension (only supported field)" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/packed_sumcheck --unpacked-log-n $i 
done

echo
echo "bivariate mlecheck w/ fermat tower, high to low" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field fermat_tower \
    --fold-direction high_to_low
done

echo
echo "bivariate mlecheck w/ univariate extension, high to low" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field univariate_extension \
    --fold-direction high_to_low
done

echo
echo "bivariate mlecheck w/ fermat tower, low to high" 
echo 
for i in $(seq $LOWER_LOG_N $UPPER_LOG_N); do
    ./../../target/release/examples/bivariate_mlecheck \
    --log-n $i \
    --field fermat_tower \
    --fold-direction low_to_high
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

echo
./zipper.sh

# print proof files sizes and delete them (lower storage)
echo
ls -lh *.bin 

echo
ls -lh *.zip
rm -f *.bin *.zip