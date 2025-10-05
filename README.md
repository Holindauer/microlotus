# Microlotus


# Build
### Tests

    cargo test                       # single threaded
    cargo test --features parallel   # multi threaded

### Examples

Single threaded release build

    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release  

Multi threaded release build
        
    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release --features parallel

Release build with perfetto call stack instrumentation

    # profile single threaded
    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release --features profile  

    # profile multi threaded
    RUSTFLAGS="-C target-cpu=native" cargo run --example pcs --release --featues "profile,parallel" 