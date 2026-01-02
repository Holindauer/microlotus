import pandas as pd

pcs_df = pd.read_json("bench_pcs.jsonl", lines=True)

def convert_str_times_to_ms_float(df):
    for c in ["commit", "prove", "verify"]:
        # µs and μs are different unicode symbols, but they look the same...
        # pandas will recognize us so we replace... 
        s = df[c].astype(str).str.replace("µs", "us", regex=False).str.replace("μs", "us", regex=False)
        # convert to time delta, then ms
        df[c] = pd.to_timedelta(s, errors="coerce").dt.total_seconds() * 1000

convert_str_times_to_ms_float(pcs_df)


print(pcs_df.dtypes)
print(pcs_df.head())