
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 8 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 8 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 8 --shout-d 4

RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 8 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 8 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 8 --shout-d 4


# RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 15 --shout-d 5
# RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 18 --shout-d 6
