from matplotlib.cbook import ls_mapper
import pandas as pd
import matplotlib.pyplot as plt
from typing import Dict, List

# converts string times to seconds
def col_to_s(series: pd.Series) -> pd.Series:
    s = series.astype(str)
    s = s.str.replace("µs", "us", regex=False).str.replace("μs", "us", regex=False)
    td = pd.to_timedelta(s, errors="coerce")
    return td.dt.total_seconds()

def plot_prove_verify_times(
    title_left: str,
    title_right: str,
    bench_dfs: Dict[str, pd.DataFrame], 
    fname: str,
    log_scale: bool = True
    ):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(15, 6))

    # Plot commit + prove times
    for bench, df in bench_dfs.items():
        d = df.sort_values("log_n")

        if "prove_plus_commit" in d.columns:
            total = d["prove_plus_commit"]

        elif "commit_plus_prove" in d.columns:
            total = d["commit_plus_prove"]

        else:
            total = d["commit"] + d["prove"]

        ax1.plot(d["log_n"], total, marker="o", label=bench)

    ax1.set_xlabel("log_n")
    ax1.set_ylabel("commit + prove (s)")
    ax1.set_title(title_left)
    ax1.grid(True, which="both")
    ax1.legend()

    if log_scale:
        ax1.set_yscale("log")

    # Plot verify times
    for bench, df in bench_dfs.items():
        d = df.sort_values("log_n")

        if "verify" in d.columns:
            verify_time = d["verify"]
            ax2.plot(d["log_n"], verify_time, marker="o", label=bench)

        if "verifier_time" in d.columns:
            verify_time = d["verifier_time"]
            ax2.plot(d["log_n"], verify_time, marker="o", label=bench)

    ax2.set_xlabel("log_n")
    ax2.set_ylabel("verify (s)")
    ax2.set_title(title_right)
    ax2.grid(True, which="both")
    ax2.legend()

    if log_scale:
        ax2.set_yscale("log")

    plt.tight_layout()
    plt.savefig(fname, dpi=200, bbox_inches="tight")
    # plt.show()

# just for basefold and microlotus
def plot_prove_verify_times_oracle_skip_comparison(
    title_left: str,
    title_right: str,
    bench_dfs: Dict[str, pd.DataFrame], 
    fname: str,
    log_scale: bool = True
    ):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(15, 6))

    # Plot commit + prove times
    for bench, df in bench_dfs.items():
        d = df.sort_values("log_n")
        ax1.plot(d["log_n"], d["prove"], marker="o", label=bench)

    ax1.set_xlabel("log_n")
    ax1.set_ylabel("prove (s)")
    ax1.set_title(title_left)
    ax1.grid(True, which="both")
    ax1.legend()

    if log_scale:
        ax1.set_yscale("log")

    # Plot verify times
    for bench, df in bench_dfs.items():
        d = df.sort_values("log_n")
        ax2.plot(d["log_n"], d["verify"], marker="o", label=bench)

    ax2.set_xlabel("log_n")
    ax2.set_ylabel("verify (s)")
    ax2.set_title(title_right)
    ax2.grid(True, which="both")
    ax2.legend()

    if log_scale:
        ax2.set_yscale("log")

    plt.tight_layout()
    plt.savefig(fname, dpi=200, bbox_inches="tight")
    # plt.show()

def save_csv_and_latex_table(df, fname, format: bool = False):
    df_copy = df.copy()

    if format:
        # converts times to human readable
        if "commit_plus_prove" in df_copy.columns:
            df_copy["commit_plus_prove"] = df_copy["commit_plus_prove"].apply(s_to_human)
        if "verify" in df_copy.columns:
            df_copy["verify"] = df_copy["verify"].apply(s_to_human)
        if "commit" in df_copy.columns:
            df_copy["commit"] = df_copy["commit"].apply(s_to_human)
        if "prove" in df_copy.columns:
            df_copy["prove"] = df_copy["prove"].apply(s_to_human)
        if "verifier_time" in df_copy.columns:
            df_copy["verifier_time"] = df_copy["verifier_time"].apply(s_to_human)
        if "prove_plus_commit" in df_copy.columns:
            df_copy["prove_plus_commit"] = df_copy["prove_plus_commit"].apply(s_to_human)
        if "proof_kib" in df_copy.columns:
            df_copy["proof_kib"] = df_copy["proof_kib"].apply(kib_to_human)


    df_copy.to_csv(fname + ".csv", index=False)
    df_copy.to_latex(fname + ".tex", index=False)

def s_to_human(x: float, decimals=1) -> str:
    if pd.isna(x):
        return ""
    if x < 1e-3:
        return f"{x*1e6:.{decimals}f}µs"
    elif x < 1:
        return f"{x*1e3:.{decimals}f}ms"
    else:
        return f"{x:.{decimals}f}s"

def kib_to_human(x: float, decimals=1) -> str:
    if pd.isna(x):
        return ""
    return f"{x:.{decimals}f} KiB"

def save_microlotus_tables(
    microlotus_odd_prime_tower_oracle_skip_1_df,
    microlotus_odd_prime_tower_oracle_skip_2_df,
    microlotus_odd_prime_tower_oracle_skip_3_df,
    microlotus_odd_prime_tower_oracle_skip_4_df
):
    microlotus_op_tow_oracle_skip_1_df_print = microlotus_odd_prime_tower_oracle_skip_1_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    microlotus_op_tow_oracle_skip_1_df_print["proof_kib"] = microlotus_op_tow_oracle_skip_1_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    microlotus_op_tow_oracle_skip_1_df_print["commit_plus_prove"] = microlotus_op_tow_oracle_skip_1_df_print["commit"] + microlotus_op_tow_oracle_skip_1_df_print["prove"]
    microlotus_op_tow_oracle_skip_1_df_print = microlotus_op_tow_oracle_skip_1_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(microlotus_op_tow_oracle_skip_1_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "microlotus_odd_prime_tower_oracle_skip_1", format = True)


    microlotus_op_tow_oracle_skip_2_df_print = microlotus_odd_prime_tower_oracle_skip_2_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    microlotus_op_tow_oracle_skip_2_df_print["proof_kib"] = microlotus_op_tow_oracle_skip_2_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    microlotus_op_tow_oracle_skip_2_df_print["commit_plus_prove"] = microlotus_op_tow_oracle_skip_2_df_print["commit"] + microlotus_op_tow_oracle_skip_2_df_print["prove"]
    microlotus_op_tow_oracle_skip_2_df_print = microlotus_op_tow_oracle_skip_2_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(microlotus_op_tow_oracle_skip_2_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "microlotus_odd_prime_tower_oracle_skip_2", format = True)


    microlotus_op_tow_oracle_skip_3_df_print = microlotus_odd_prime_tower_oracle_skip_3_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    microlotus_op_tow_oracle_skip_3_df_print["proof_kib"] = microlotus_op_tow_oracle_skip_3_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    microlotus_op_tow_oracle_skip_3_df_print["commit_plus_prove"] = microlotus_op_tow_oracle_skip_3_df_print["commit"] + microlotus_op_tow_oracle_skip_3_df_print["prove"]
    microlotus_op_tow_oracle_skip_3_df_print = microlotus_op_tow_oracle_skip_3_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(microlotus_op_tow_oracle_skip_3_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "microlotus_odd_prime_tower_oracle_skip_3", format = True)


    microlotus_op_tow_oracle_skip_4_df_print = microlotus_odd_prime_tower_oracle_skip_4_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    microlotus_op_tow_oracle_skip_4_df_print["proof_kib"] = microlotus_op_tow_oracle_skip_4_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    microlotus_op_tow_oracle_skip_4_df_print["commit_plus_prove"] = microlotus_op_tow_oracle_skip_4_df_print["commit"] + microlotus_op_tow_oracle_skip_4_df_print["prove"]
    microlotus_op_tow_oracle_skip_4_df_print = microlotus_op_tow_oracle_skip_4_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(microlotus_op_tow_oracle_skip_4_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "microlotus_odd_prime_tower_oracle_skip_4", format = True)


def save_basefold_goldilocks3_tables(
    basefold_goldilocks3_oracle_skip_1_df,
    basefold_goldilocks3_oracle_skip_2_df,
    basefold_goldilocks3_oracle_skip_3_df,
    basefold_goldilocks3_oracle_skip_4_df
):
    basefold_goldilocks3_oracle_skip_1_df_print = basefold_goldilocks3_oracle_skip_1_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_goldilocks3_oracle_skip_1_df_print["proof_kib"] = basefold_goldilocks3_oracle_skip_1_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_goldilocks3_oracle_skip_1_df_print["commit_plus_prove"] = basefold_goldilocks3_oracle_skip_1_df_print["commit"] + basefold_goldilocks3_oracle_skip_1_df_print["prove"]
    basefold_goldilocks3_oracle_skip_1_df_print = basefold_goldilocks3_oracle_skip_1_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_goldilocks3_oracle_skip_1_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_goldilocks3_oracle_skip_1", format = True)


    basefold_goldilocks3_oracle_skip_2_df_print = basefold_goldilocks3_oracle_skip_2_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_goldilocks3_oracle_skip_2_df_print["proof_kib"] = basefold_goldilocks3_oracle_skip_2_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_goldilocks3_oracle_skip_2_df_print["commit_plus_prove"] = basefold_goldilocks3_oracle_skip_2_df_print["commit"] + basefold_goldilocks3_oracle_skip_2_df_print["prove"]
    basefold_goldilocks3_oracle_skip_2_df_print = basefold_goldilocks3_oracle_skip_2_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_goldilocks3_oracle_skip_2_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_goldilocks3_oracle_skip_2", format = True)


    basefold_goldilocks3_oracle_skip_3_df_print = basefold_goldilocks3_oracle_skip_3_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_goldilocks3_oracle_skip_3_df_print["proof_kib"] = basefold_goldilocks3_oracle_skip_3_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_goldilocks3_oracle_skip_3_df_print["commit_plus_prove"] = basefold_goldilocks3_oracle_skip_3_df_print["commit"] + basefold_goldilocks3_oracle_skip_3_df_print["prove"]
    basefold_goldilocks3_oracle_skip_3_df_print = basefold_goldilocks3_oracle_skip_3_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_goldilocks3_oracle_skip_3_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_goldilocks3_oracle_skip_3", format = True)


    basefold_goldilocks3_oracle_skip_4_df_print = basefold_goldilocks3_oracle_skip_4_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_goldilocks3_oracle_skip_4_df_print["proof_kib"] = basefold_goldilocks3_oracle_skip_4_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_goldilocks3_oracle_skip_4_df_print["commit_plus_prove"] = basefold_goldilocks3_oracle_skip_4_df_print["commit"] + basefold_goldilocks3_oracle_skip_4_df_print["prove"]
    basefold_goldilocks3_oracle_skip_4_df_print = basefold_goldilocks3_oracle_skip_4_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_goldilocks3_oracle_skip_4_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_goldilocks3_oracle_skip_4", format = True)



def save_basefold_odd_prime_tower_tables(
    basefold_odd_prime_tower_oracle_skip_1_df,
    basefold_odd_prime_tower_oracle_skip_2_df,
    basefold_odd_prime_tower_oracle_skip_3_df,
    # basefold_odd_prime_tower_oracle_skip_4_df
):
    basefold_odd_prime_tower_oracle_skip_1_df_print = basefold_odd_prime_tower_oracle_skip_1_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_odd_prime_tower_oracle_skip_1_df_print["proof_kib"] = basefold_odd_prime_tower_oracle_skip_1_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_odd_prime_tower_oracle_skip_1_df_print["commit_plus_prove"] = basefold_odd_prime_tower_oracle_skip_1_df_print["commit"] + basefold_odd_prime_tower_oracle_skip_1_df_print["prove"]
    basefold_odd_prime_tower_oracle_skip_1_df_print = basefold_odd_prime_tower_oracle_skip_1_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_odd_prime_tower_oracle_skip_1_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_odd_prime_tower_oracle_skip_1", format = True)


    basefold_odd_prime_tower_oracle_skip_2_df_print = basefold_odd_prime_tower_oracle_skip_2_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_odd_prime_tower_oracle_skip_2_df_print["proof_kib"] = basefold_odd_prime_tower_oracle_skip_2_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_odd_prime_tower_oracle_skip_2_df_print["commit_plus_prove"] = basefold_odd_prime_tower_oracle_skip_2_df_print["commit"] + basefold_odd_prime_tower_oracle_skip_2_df_print["prove"]
    basefold_odd_prime_tower_oracle_skip_2_df_print = basefold_odd_prime_tower_oracle_skip_2_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_odd_prime_tower_oracle_skip_2_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_odd_prime_tower_oracle_skip_2", format = True)


    basefold_odd_prime_tower_oracle_skip_3_df_print = basefold_odd_prime_tower_oracle_skip_3_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # convert bytes to kib
    basefold_odd_prime_tower_oracle_skip_3_df_print["proof_kib"] = basefold_odd_prime_tower_oracle_skip_3_df_print["proof_bytes"] / 1024.0
    # create column for commit + prove, drop the prove/commit columns
    basefold_odd_prime_tower_oracle_skip_3_df_print["commit_plus_prove"] = basefold_odd_prime_tower_oracle_skip_3_df_print["commit"] + basefold_odd_prime_tower_oracle_skip_3_df_print["prove"]
    basefold_odd_prime_tower_oracle_skip_3_df_print = basefold_odd_prime_tower_oracle_skip_3_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # save csv and latex table
    save_csv_and_latex_table(basefold_odd_prime_tower_oracle_skip_3_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_odd_prime_tower_oracle_skip_3", format = True)


    # basefold_odd_prime_tower_oracle_skip_4_df_print = basefold_odd_prime_tower_oracle_skip_4_df.copy()[["log_n", "commit", "prove", "verify", "proof_bytes"]]
    # # convert bytes to kib
    # basefold_odd_prime_tower_oracle_skip_4_df_print["proof_kib"] = basefold_odd_prime_tower_oracle_skip_4_df_print["proof_bytes"] / 1024.0
    # # create column for commit + prove, drop the prove/commit columns
    # basefold_odd_prime_tower_oracle_skip_4_df_print["commit_plus_prove"] = basefold_odd_prime_tower_oracle_skip_4_df_print["commit"] + basefold_odd_prime_tower_oracle_skip_4_df_print["prove"]
    # basefold_odd_prime_tower_oracle_skip_4_df_print = basefold_odd_prime_tower_oracle_skip_4_df_print.drop(columns=["commit", "prove", "proof_bytes"])
    # # save csv and latex table
    # save_csv_and_latex_table(basefold_odd_prime_tower_oracle_skip_4_df_print[["log_n", "commit_plus_prove", "verify", "proof_kib"]], "basefold_odd_prime_tower_oracle_skip_4", format = True)


def save_brakedown_tables(
    brakedown_ft127_df,
    brakedown_ft255_df
):
    # reorder commit_plus_prove and verify columns
    brakedown_ft127_df_print = brakedown_ft127_df.copy()[["log_n", "commit_plus_prove", "verify"]]
    brakedown_ft255_df_print = brakedown_ft255_df.copy()[["log_n", "commit_plus_prove", "verify"]]
    # save
    save_csv_and_latex_table(brakedown_ft127_df_print, "brakedown_ft127", format = True)
    save_csv_and_latex_table(brakedown_ft255_df_print, "brakedown_ft255", format = True)



def make_compare_df(microlotus_df: pd.DataFrame, base_df: pd.DataFrame) -> pd.DataFrame:
    mic = microlotus_df[["log_n", "commit", "prove", "verify"]].copy()
    base = base_df[["log_n", "commit", "prove", "verify"]].copy()

    mic = mic.rename(columns={
        "commit": "mic_commit",
        "prove": "mic_prove",
        "verify": "mic_verify",
    })

    base = base.rename(columns={
        "commit": "base_commit",
        "prove": "base_prove",
        "verify": "base_verify",
    })

    out = mic.merge(base, on="log_n", how="inner").sort_values("log_n").reset_index(drop=True)

    out["commit_speedup"] = out["base_commit"] / out["mic_commit"]
    out["prove_speedup"]  = out["base_prove"]  / out["mic_prove"]
    out["verify_speedup"] = out["base_verify"] / out["mic_verify"]

    # keep only speedusp
    out = out[["log_n", "commit_speedup", "prove_speedup", "verify_speedup"]]

    return out
    
def x_to_human(x: float, decimals: int = 2) -> str:
    assert not pd.isna(x)
    return f"{x:.{decimals}f}x"

if __name__ == "__main__":
    print("plotting...")

    # read data
    microlotus_odd_prime_tower_oracle_skip_1_df = pd.read_json("pcs_bench/microlotus_odd_prime_tower_oracle_skip_1.jsonl", lines=True)
    microlotus_odd_prime_tower_oracle_skip_2_df = pd.read_json("pcs_bench/microlotus_odd_prime_tower_oracle_skip_2.jsonl", lines=True)
    microlotus_odd_prime_tower_oracle_skip_3_df = pd.read_json("pcs_bench/microlotus_odd_prime_tower_oracle_skip_3.jsonl", lines=True)
    microlotus_odd_prime_tower_oracle_skip_4_df = pd.read_json("pcs_bench/microlotus_odd_prime_tower_oracle_skip_4.jsonl", lines=True)

    basefold_goldilocks3_oracle_skip_1_df = pd.read_json("pcs_bench/basefold_goldilocks3_oracle_skip_1.jsonl", lines=True)
    basefold_goldilocks3_oracle_skip_2_df = pd.read_json("pcs_bench/basefold_goldilocks3_oracle_skip_2.jsonl", lines=True)
    basefold_goldilocks3_oracle_skip_3_df = pd.read_json("pcs_bench/basefold_goldilocks3_oracle_skip_3.jsonl", lines=True)
    basefold_goldilocks3_oracle_skip_4_df = pd.read_json("pcs_bench/basefold_goldilocks3_oracle_skip_4.jsonl", lines=True)

    basefold_odd_prime_tower_oracle_skip_1_df = pd.read_json("pcs_bench/basefold_odd_prime_tower16_oracle_skip_1.jsonl", lines=True)
    basefold_odd_prime_tower_oracle_skip_2_df = pd.read_json("pcs_bench/basefold_odd_prime_tower16_oracle_skip_2.jsonl", lines=True)
    basefold_odd_prime_tower_oracle_skip_3_df = pd.read_json("pcs_bench/basefold_odd_prime_tower16_oracle_skip_3.jsonl", lines=True)
    basefold_odd_prime_tower_oracle_skip_4_df = pd.read_json("pcs_bench/basefold_odd_prime_tower16_oracle_skip_4.jsonl", lines=True)

    brakedown_ft127_df = pd.read_json("brakedown_bench/brakedown_ft127.jsonl", lines=True)
    brakedown_ft255_df = pd.read_json("brakedown_bench/brakedown_ft255.jsonl", lines=True)

    whir_goldilocks3_fold1 = pd.read_json("whir_bench/bench_whir_fold_arity_1.jsonl", lines=True)
    whir_goldilocks3_fold2 = pd.read_json("whir_bench/bench_whir_fold_arity_2.jsonl", lines=True)
    whir_goldilocks3_fold3 = pd.read_json("whir_bench/bench_whir_fold_arity_3.jsonl", lines=True)
    whir_goldilocks3_fold4 = pd.read_json("whir_bench/bench_whir_fold_arity_4.jsonl", lines=True)

    # string to numeric conversions
    for col in ["commit", "prove", "verify"]:
        # microlotus
        microlotus_odd_prime_tower_oracle_skip_1_df[col] = col_to_s(microlotus_odd_prime_tower_oracle_skip_1_df[col])
        microlotus_odd_prime_tower_oracle_skip_2_df[col] = col_to_s(microlotus_odd_prime_tower_oracle_skip_2_df[col])
        microlotus_odd_prime_tower_oracle_skip_3_df[col] = col_to_s(microlotus_odd_prime_tower_oracle_skip_3_df[col])
        microlotus_odd_prime_tower_oracle_skip_4_df[col] = col_to_s(microlotus_odd_prime_tower_oracle_skip_4_df[col])

        # basefold
        basefold_goldilocks3_oracle_skip_1_df[col] = col_to_s(basefold_goldilocks3_oracle_skip_1_df[col])
        basefold_goldilocks3_oracle_skip_2_df[col] = col_to_s(basefold_goldilocks3_oracle_skip_2_df[col])
        basefold_goldilocks3_oracle_skip_3_df[col] = col_to_s(basefold_goldilocks3_oracle_skip_3_df[col])
        basefold_goldilocks3_oracle_skip_4_df[col] = col_to_s(basefold_goldilocks3_oracle_skip_4_df[col])

        # basefold odd prime tower
        basefold_odd_prime_tower_oracle_skip_1_df[col] = col_to_s(basefold_odd_prime_tower_oracle_skip_1_df[col])
        basefold_odd_prime_tower_oracle_skip_2_df[col] = col_to_s(basefold_odd_prime_tower_oracle_skip_2_df[col])
        basefold_odd_prime_tower_oracle_skip_3_df[col] = col_to_s(basefold_odd_prime_tower_oracle_skip_3_df[col])
        # basefold_odd_prime_tower_oracle_skip_4_df[col] = col_to_s(basefold_odd_prime_tower_oracle_skip_4_df[col])


    for col in ["prove_plus_commit", "verifier_time"]:
        whir_goldilocks3_fold1[col] = col_to_s(whir_goldilocks3_fold1[col])
        whir_goldilocks3_fold2[col] = col_to_s(whir_goldilocks3_fold2[col])
        whir_goldilocks3_fold3[col] = col_to_s(whir_goldilocks3_fold3[col])
        whir_goldilocks3_fold4[col] = col_to_s(whir_goldilocks3_fold4[col])

    for col in ["prove", "verify", "commit_plus_prove"]:
        brakedown_ft127_df[col] = col_to_s(brakedown_ft127_df[col])
        brakedown_ft255_df[col] = col_to_s(brakedown_ft255_df[col])


    # compute speedups
    # microlotus_odd_prime_tower_oracle_skip_1_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_1_df, basefold_goldilocks3_oracle_skip_1_df, ["commit", "prove", "verify"])
    # microlotus_odd_prime_tower_oracle_skip_2_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_2_df, basefold_goldilocks3_oracle_skip_2_df, ["commit", "prove", "verify"])
    # microlotus_odd_prime_tower_oracle_skip_3_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_3_df, basefold_goldilocks3_oracle_skip_3_df, ["commit", "prove", "verify"])
    # microlotus_odd_prime_tower_oracle_skip_4_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_4_df, basefold_goldilocks3_oracle_skip_4_df, ["commit", "prove", "verify"])

    # microlotus_odd_prime_tower_oracle_skip_4_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_4_df, basefold_goldilocks3_oracle_skip_4_df, ["prove", "verify", "commit"])
    # basefold_goldilocks3_oracle_skip_1_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_1_df, basefold_goldilocks3_oracle_skip_1_df, ["prove", "verify", "commit"])
    # basefold_goldilocks3_oracle_skip_2_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_2_df, basefold_goldilocks3_oracle_skip_2_df, ["prove", "verify", "commit"])
    # basefold_goldilocks3_oracle_skip_3_speedups = compute_speedups(microlotus_odd_prime_tower_oracle_skip_3_df, basefold_goldilocks3_oracle_skip_3_df, ["prove", "verify", "commit"])


    # save latex tables

    save_brakedown_tables(
        brakedown_ft127_df.copy(),
        brakedown_ft255_df.copy()
    )
    save_csv_and_latex_table(whir_goldilocks3_fold1, "whir_goldilocks3_fold1", format = True)
    save_csv_and_latex_table(whir_goldilocks3_fold2, "whir_goldilocks3_fold2", format = True)
    save_csv_and_latex_table(whir_goldilocks3_fold3, "whir_goldilocks3_fold3", format = True)
    save_csv_and_latex_table(whir_goldilocks3_fold4, "whir_goldilocks3_fold4", format = True)


    save_microlotus_tables(
        microlotus_odd_prime_tower_oracle_skip_1_df.copy(),
        microlotus_odd_prime_tower_oracle_skip_2_df.copy(),
        microlotus_odd_prime_tower_oracle_skip_3_df.copy(),
        microlotus_odd_prime_tower_oracle_skip_4_df.copy(),
    )
    save_basefold_goldilocks3_tables(
        basefold_goldilocks3_oracle_skip_1_df.copy(),
        basefold_goldilocks3_oracle_skip_2_df.copy(),
        basefold_goldilocks3_oracle_skip_3_df.copy(),
        basefold_goldilocks3_oracle_skip_4_df.copy()
    )

    save_basefold_odd_prime_tower_tables(
        basefold_odd_prime_tower_oracle_skip_1_df.copy(),
        basefold_odd_prime_tower_oracle_skip_2_df.copy(),
        basefold_odd_prime_tower_oracle_skip_3_df.copy(),
        # basefold_odd_prime_tower_oracle_skip_4_df.copy()
    )


    # speedups and save
    speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_1 = make_compare_df(microlotus_odd_prime_tower_oracle_skip_1_df, basefold_odd_prime_tower_oracle_skip_1_df)
    speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_2 = make_compare_df(microlotus_odd_prime_tower_oracle_skip_2_df, basefold_odd_prime_tower_oracle_skip_2_df)
    speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_3 = make_compare_df(microlotus_odd_prime_tower_oracle_skip_3_df, basefold_odd_prime_tower_oracle_skip_3_df)
    # speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_4 = make_compare_df(microlotus_odd_prime_tower_oracle_skip_4_df, basefold_odd_prime_tower_oracle_skip_4_df)

    speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_1[["commit_speedup","prove_speedup","verify_speedup"]] = \
        speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_1[["commit_speedup","prove_speedup","verify_speedup"]].round(2).map(x_to_human)
    save_csv_and_latex_table(speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_1, "speedups_microlotus_v_basefold_odd_prime_tower_oracle_skip_1", format = True)


    # plot oracle skip 1/folding arity 1 times
    plot_prove_verify_times(
        "Combined Commit + Prove Time vs N. Vars, r7iz.8xlarge",
        "Verify Time vs N. Vars, r7iz.8xlarge",
        {
            "Microlotus, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_1_df,
            "Basefold, Deg. 3 Goldilocks": basefold_goldilocks3_oracle_skip_1_df,
            # "Basefold Deg. 16 Odd Prime Tower Char 257": basefold_odd_prime_tower_oracle_skip_1_df,
            "WHIR, Deg. 3 Goldilocks": whir_goldilocks3_fold1,
            # "Brakedown, FT127": brakedown_ft127_df,
            "Brakedown, FT255": brakedown_ft255_df 
        },
        fname="microlotus_odd_prime_tower_oracle_skip_1_folding_arity_1.pdf",
        log_scale=True
    )

    # plot oracle skip 1/folding arity 1 times
    plot_prove_verify_times_oracle_skip_comparison(
        "Oracle Skip 1,2,3,4: Prove Time vs N. Vars, r7iz.8xlarge",
        "Oracle Skip 1,2,3,4: Verify Time vs N. Vars, r7iz.8xlarge",
        {
            "Microlotus, Skip=1, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_1_df,
            "Microlotus, Skip=2, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_2_df,
            "Microlotus, Skip=3, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_3_df,
            "Microlotus, Skip=4, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_4_df,
        },
        fname="microlotus_odd_prime_tower_oracle_skip_comparison.pdf",
        log_scale=True
    )

    # plot oracle skip 1/folding arity 1 times
    plot_prove_verify_times_oracle_skip_comparison(
        "Oracle Skip 1,2,3,4: Prove Time vs N. Vars, r7iz.8xlarge",
        "Oracle Skip 1,2,3,4: Verify Time vs N. Vars, r7iz.8xlarge",
        {
            "Basefold, Skip=1, Deg. 3 Goldilocks": basefold_goldilocks3_oracle_skip_1_df,
            "Basefold, Skip=2, Deg. 3 Goldilocks": basefold_goldilocks3_oracle_skip_2_df,
            "Basefold, Skip=3, Deg. 3 Goldilocks": basefold_goldilocks3_oracle_skip_3_df,
            "Basefold, Skip=4, Deg. 3 Goldilocks": basefold_goldilocks3_oracle_skip_4_df,
        },
        fname="basefold_goldilocks3_oracle_skip_comparison.pdf",
        log_scale=True
    )

    # oracle skip 1/folding arity 1 times
    plot_prove_verify_times_oracle_skip_comparison(
        "Oracle Skip 1,2,3,4: Prove Time vs N. Vars, r7iz.8xlarge",
        "Oracle Skip 1,2,3,4: Verify Time vs N. Vars, r7iz.8xlarge",
        {
            "Basefold, Skip=1, Deg. 16 Odd Prime Tower Char 257": basefold_odd_prime_tower_oracle_skip_1_df,
            "Basefold, Skip=2, Deg. 16 Odd Prime Tower Char 257": basefold_odd_prime_tower_oracle_skip_2_df,
            "Basefold, Skip=3, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_3_df,
            # "Basefold, Skip=4, Deg. 16 Odd Prime Tower Char 257": microlotus_odd_prime_tower_oracle_skip_4_df,
        },
        fname="basefold_odd_prime_tower_oracle_skip_comparison.pdf",
        log_scale=True
    )