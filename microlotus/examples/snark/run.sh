# fri binius log_n=8, shout_d=1,2,4
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 8 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 8 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 8 --shout-d 4

# basefold log_n=8, shout_d=1,2,4
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 8 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 8 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 8 --shout-d 4

# fri binius log_n=12, shout_d=1,2,3,4,6
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 12 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 12 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 12 --shout-d 3
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 12 --shout-d 4
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 12 --shout-d 6

# basefold log_n=12, shout_d=1,2,3,4,6
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 12 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 12 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 12 --shout-d 3
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 12 --shout-d 4
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 12 --shout-d 6

# fri binius log_n=16, shout_d=1,2,4,8
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 16 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 16 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 16 --shout-d 4
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend fri_binius --log-n-gates 16 --shout-d 8

# basefold log_n=16, shout_d=1,2,4,8
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 16 --shout-d 1
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 16 --shout-d 2
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 16 --shout-d 4
RUSTFLAGS="-C target-cpu=native" cargo run --example snark_example_circuit --release -- --pcs-backend basefold --log-n-gates 16 --shout-d 8