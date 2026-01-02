CREATE TABLE pcs (
    id                INTEGER PRIMARY KEY AUTOINCREMENT,
    
    pcs               TEXT NOT NULL,        
    log_n             TEXT,                      
    inv_log_rate      TEXT,
    num_fri_queries   TEXT,
    oracle_skip_arity TEXT,
    proof_bytes       TEXT,
    commit_time       TEXT,                
    prove_time        TEXT,            
    verify_time       TEXT,        

    UNIQUE(pcs, log_n, inv_log_rate, num_fri_queries, oracle_skip_arity)
);
