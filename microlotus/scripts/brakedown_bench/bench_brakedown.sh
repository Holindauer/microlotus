#!/bin/bash

# benchmark script for brakedown
# requires nightly rust

RAYON_NUM_THREADS=1 cargo +nightly bench -p lcpc-brakedown-pc --features bench commit
RAYON_NUM_THREADS=1 cargo +nightly bench -p lcpc-brakedown-pc --features bench prove
RAYON_NUM_THREADS=1 cargo +nightly bench -p lcpc-brakedown-pc --features bench verify
