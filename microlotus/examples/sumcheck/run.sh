# bivariate mlecheck, high to low folding, log_n=8,12,16,20, fermat tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 8 --fold-direction high_to_low --field fermat_tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 12 --fold-direction high_to_low --field fermat_tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 16 --fold-direction high_to_low --field fermat_tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 20 --fold-direction high_to_low --field fermat_tower

# bivariate mlecheck, low to high folding, log_n=8,12,16,20, fermat tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 8 --fold-direction low_to_high --field fermat_tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 12 --fold-direction low_to_high --field fermat_tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 16 --fold-direction low_to_high --field fermat_tower
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 20 --fold-direction low_to_high --field fermat_tower

# bivariate mlecheck, high to low folding, log_n=8,12,16,20, fermat univariate extensions
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 8 --fold-direction high_to_low --field univariate_extension
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 12 --fold-direction high_to_low --field univariate_extension
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 16 --fold-direction high_to_low --field univariate_extension
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 20 --fold-direction high_to_low --field univariate_extension

# bivariate mlecheck, low to high folding, log_n=8,12,16,20, fermat univariate extensions
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 8 --fold-direction low_to_high --field univariate_extension
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 12 --fold-direction low_to_high --field univariate_extension
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 16 --fold-direction low_to_high --field univariate_extension
RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 20 --fold-direction low_to_high --field univariate_extension

# packed sumcheck, high to low folding, log_n=8,12,16,20, fermat univariate extension
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 8 --fold-direction high_to_low
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 12 --fold-direction high_to_low
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 16 --fold-direction high_to_low
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 20 --fold-direction high_to_low

# packed sumcheck, low to high folding, log_n=8,12,16,20, fermat univariate extension
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 8 --fold-direction low_to_high
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 12 --fold-direction low_to_high
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 16 --fold-direction low_to_high
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 20 --fold-direction low_to_high

# interleaved zerocheck fri, log_n=8,12,16,20 inv_log_rate=1, num_fri_queries=10
RUSTFLAGS="-C target-cpu=native" cargo run --example interleaved_zerocheck_fri --release  -- --n-vars 8 --inv-log-rate 1 --num-fri-queries 10
RUSTFLAGS="-C target-cpu=native" cargo run --example interleaved_zerocheck_fri --release  -- --n-vars 12 --inv-log-rate 1 --num-fri-queries 10
RUSTFLAGS="-C target-cpu=native" cargo run --example interleaved_zerocheck_fri --release  -- --n-vars 16 --inv-log-rate 1 --num-fri-queries 10
RUSTFLAGS="-C target-cpu=native" cargo run --example interleaved_zerocheck_fri --release  -- --n-vars 20 --inv-log-rate 1 --num-fri-queries 10

# zerocheck + basefold, log_n=8,12,16,20 inv_log_rate=1, num_fri_queries=10
RUSTFLAGS="-C target-cpu=native" cargo run --example zerocheck --release -- --n-vars 8 --inv-log-rate 1 --num-fri-queries 10
RUSTFLAGS="-C target-cpu=native" cargo run --example zerocheck --release -- --n-vars 12 --inv-log-rate 1 --num-fri-queries 10
RUSTFLAGS="-C target-cpu=native" cargo run --example zerocheck --release -- --n-vars 16 --inv-log-rate 1 --num-fri-queries 10
RUSTFLAGS="-C target-cpu=native" cargo run --example zerocheck --release -- --n-vars 20 --inv-log-rate 1 --num-fri-queries 10

echo 
echo "Proof sizes:"
ls -lh *.bin

rm *.perfetto-trace
rm *.bin 