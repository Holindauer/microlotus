# import pandas as pd
# import sqlite3

# def convert_str_times_to_ms_float(df):
#     for c in ["commit", "prove", "verify"]:
#         # µs and μs are different unicode symbols, but they look the same...
#         # pandas will recognize us so we replace... 
#         s = df[c].astype(str).str.replace("µs", "us", regex=False).str.replace("μs", "us", regex=False)
#         # convert to time delta, then ms
#         df[c] = pd.to_timedelta(s, errors="coerce").dt.total_seconds() * 1000

# if __name__ == "__main__":
#     pcs_df = pd.read_json("bench_pcs.jsonl", lines=True)

#     convert_str_times_to_ms_float(pcs_df)

#     rows = []
#     for _, row in pcs_df.iterrows():
#         rows.append((
#             row["bench"],  
#             int(row["log_n"]),
#             int(row["inv_log_rate"]),
#             int(row["num_fri_queries"]),
#             int(row["oracle_skip_arity"]),
#             int(row["proof_bytes"]),
#             float(row["commit"]),
#             float(row["prove"]),
#             float(row["verify"]),
#         ))

#     conn = sqlite3.connect("benchmarks.db")
#     insert_sql = "INSERT INTO pcs (pcs, log_n, inv_log_rate, num_fri_queries, oracle_skip_arity, proof_bytes, commit_time_ms, prove_time_ms, verify_time_ms) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)"
#     with conn:
#         conn.executemany(insert_sql, rows)
#     conn.close()


import pandas as pd
import sqlite3

def convert_str_times_to_ms_float(df):
    # for c in ["commit", "prove", "verify"]:
    for c in ["prove"]:

        # µs and μs are different unicode symbols, but they look the same...
        # pandas will recognize us so we replace... 
        s = df[c].astype(str).str.replace("µs", "us", regex=False).str.replace("μs", "us", regex=False)
        # convert to time delta, then ms
        df[c] = pd.to_timedelta(s, errors="coerce").dt.total_seconds() * 1000

# sumcheck
if __name__ == "__main__":
    sumcheck_df = pd.read_json("bench_sumcheck.jsonl", lines=True)

    convert_str_times_to_ms_float(sumcheck_df)
    # sumcheck_df = sumcheck_df.drop(columns=["relate_packed_and_unpacked_claims", "compute_sum_claim"])
    sumcheck_df = sumcheck_df.drop(columns=["field", "compute_sum_claim"])


    sumcheck_df.to_csv("bench_sumcheck.csv", index=False)



# !

# if __name__ == "__main__":
#     pcs_df = pd.read_json("bench_pcs.jsonl", lines=True)

#     convert_str_times_to_ms_float(pcs_df)

#     # remove inv log rate, num fri queries, oracle skip arity columns 
#     pcs_df = pcs_df.drop(columns=["inv_log_rate", "num_fri_queries"])

#     # rows = []
#     # for _, row in pcs_df.iterrows():
#     #     rows.append((
#     #         row["bench"],  
#     #         int(row["log_n"]),
#     #         float(row["commit"]),
#     #         float(row["prove"]),
#     #         float(row["verify"]),
#     #         int(row["proof_bytes"]),
#     #         # int(row["inv_log_rate"]),
#     #         # int(row["num_fri_queries"]),
#     #         # int(row["oracle_skip_arity"]),

#     #     ))

#     pcs_df.to_csv("bench_pcs.csv", index=False)

#     # conn = sqlite3.connect("benchmarks.db")
#     # insert_sql = "INSERT INTO pcs (pcs, log_n, inv_log_rate, num_fri_queries, oracle_skip_arity, proof_bytes, commit_time_ms, prove_time_ms, verify_time_ms) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)"
#     # with conn:
#     #     conn.executemany(insert_sql, rows)
#     # conn.close()