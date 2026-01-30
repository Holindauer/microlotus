import pandas as pd

def convert_str_times_to_ms_float(df):
    for c in ["preprocess", "commit", "prove", "verify"]:
        # µs and μs are different unicode symbols, but they look the same...
        # pandas will recognize us so we replace... 
        s = df[c].astype(str).str.replace("µs", "us", regex=False).str.replace("μs", "us", regex=False)
        # convert to time delta, then ms
        df[c] = pd.to_timedelta(s, errors="coerce").dt.total_seconds() * 1000

if __name__ == "__main__":
    snark_d_param_df = pd.read_json("bench_d_param.jsonl", lines=True)
    convert_str_times_to_ms_float(snark_d_param_df)
    snark_d_param_df.to_csv("bench_d_param.csv", index=False)