RUSTFLAGS="-C target-cpu=native" cargo run --example basefold --release -- --log-n 8
RUSTFLAGS="-C target-cpu=native" cargo run --example basefold --release -- --log-n 16
RUSTFLAGS="-C target-cpu=native" cargo run --example basefold --release -- --log-n 24

RUSTFLAGS="-C target-cpu=native" cargo run --example fri_binius --release -- --log-n 8
RUSTFLAGS="-C target-cpu=native" cargo run --example fri_binius --release -- --log-n 16
RUSTFLAGS="-C target-cpu=native" cargo run --example fri_binius --release -- --log-n 24