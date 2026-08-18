# Reproducing Benchmarks

In this directory there are benchmark .log files collected on a MacBook Pro M4 Laptop with 48 GB RAM. 


To reproduce the .log files for PCS benchmarks

    nohup ./bench_pcs.sh > bench_pcs.log 2>&1 &

To reproduce the .log files for Falcon aggregation benchmarks

    nohup ./bench_falcon.sh > bench_falcon.log 2>&1 &
