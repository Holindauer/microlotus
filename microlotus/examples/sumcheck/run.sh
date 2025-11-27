# # bivariate mlecheck, high to low folding, log_n=8,12,16,20
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 8 --fold-direction high_to_low
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 12 --fold-direction high_to_low
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 16 --fold-direction high_to_low
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 20 --fold-direction high_to_low

# # bivariate mlecheck, low to high folding, log_n=8,12,16,20
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 8 --fold-direction low_to_high
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 12 --fold-direction low_to_high
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 16 --fold-direction low_to_high
# RUSTFLAGS="-C target-cpu=native" cargo run --example bivariate_mlecheck -- --log-n 20 --fold-direction low_to_high

# packed sumcheck, high to low folding, log_n=8,12,16,20
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 8 --fold-direction high_to_low
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 12 --fold-direction high_to_low
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 16 --fold-direction high_to_low
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 20 --fold-direction high_to_low

# packed sumcheck, low to high folding, log_n=8,12,16,20
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 8 --fold-direction low_to_high
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 12 --fold-direction low_to_high
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 16 --fold-direction low_to_high
RUSTFLAGS="-C target-cpu=native" cargo run --example packed_sumcheck -- --unpacked-log-n 20 --fold-direction low_to_high


rm *.perfetto-trace
rm *.bin 