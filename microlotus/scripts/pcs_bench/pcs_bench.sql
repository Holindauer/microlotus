CREATE TABLE pcs (
    id                INTEGER PRIMARY KEY AUTOINCREMENT,

    pcs               TEXT NOT NULL,
    log_n             INTEGER NOT NULL,
    inv_log_rate      INTEGER NOT NULL,
    num_fri_queries   INTEGER NOT NULL,
    oracle_skip_arity INTEGER NOT NULL,
    proof_bytes       INTEGER NOT NULL,

    commit_time_ms    REAL NOT NULL,
    prove_time_ms     REAL NOT NULL,
    verify_time_ms    REAL NOT NULL,

    UNIQUE(pcs, log_n, inv_log_rate, num_fri_queries, oracle_skip_arity)
);