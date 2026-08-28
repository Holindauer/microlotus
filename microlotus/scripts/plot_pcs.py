#!/usr/bin/env python3
import csv, json, re, sys
from pathlib import Path
import matplotlib.pyplot as plt

src = Path(sys.argv[1])
out = Path(sys.argv[2] if len(sys.argv) > 2 else "plots")
out.mkdir(exist_ok=True)

rows = []
for line in src.read_text().splitlines():
    try:
        rows.append(json.loads(line))
    except json.JSONDecodeError:
        pass

def ms(x):
    n, u = re.fullmatch(r"([\d.]+)(µs|ms|s)", x).groups()
    return float(n) * {"µs": .001, "ms": 1, "s": 1000}[u]

for r in rows:
    for k in ("commit", "prove", "verify"):
        r[k + "_ms"] = ms(r[k])

cols = ["bench", "log_n", "oracle_skip_arity",
        "commit_ms", "prove_ms", "verify_ms",
        "proof_bytes", "proof_bytes_zipped"]

with open(out / "benchmarks.csv", "w", newline="") as f:
    w = csv.DictWriter(f, cols, extrasaction="ignore")
    w.writeheader()
    w.writerows(rows)

with open(out / "benchmarks.tex", "w") as f:
    f.write("\\begin{table}[H]\n")
    f.write("\\centering\n")
    f.write("\\scriptsize\n")
    f.write("\\setlength{\\tabcolsep}{4pt}\n")
    f.write("\\begin{tabular}{lrrrrrrr}\n")
    f.write("    \\toprule\n")
    f.write(
        r"    Bench & $\log_2 n$ & Arity & Commit (ms) & Prove (ms) "
        r"& Verify (ms) & Proof (B) & Zipped (B) \\" + "\n"
    )
    f.write("    \\midrule\n")
    for r in rows:
        f.write(
            f"    {r['bench']} & {r['log_n']} & {r['oracle_skip_arity']} & "
            f"{r['commit_ms']:.3f} & {r['prove_ms']:.3f} & {r['verify_ms']:.3f} & "
            f"{r['proof_bytes']} & {r['proof_bytes_zipped']} \\\\\n"
        )
    f.write("    \\bottomrule\n")
    f.write("\\end{tabular}\n")
    f.write(
        "\\caption{Polynomial-commitment benchmarks for \\textsc{Microlotus} "
        "and Basefold. $\\log_2 n$ is the number of variables and arity is "
        "the folding arity.}\n"
    )
    f.write("\\label{tab:pcs-microlotus-basefold}\n")
    f.write("\\end{table}\n")

plots = [
    ("commit_ms", "Commit time (ms)", "commit.png"),
    ("prove_ms", "Prove time (ms)", "prove.png"),
    ("verify_ms", "Verify time (ms)", "verify.png"),
    ("proof_bytes", "Proof size (bytes)", "proof.png"),
]

for y, label, name in plots:
    plt.figure(figsize=(7, 4))
    series = {}
    for r in rows:
        key = (r["bench"], r["oracle_skip_arity"])
        series.setdefault(key, []).append(r)

    for (bench, arity), rs in series.items():
        rs.sort(key=lambda r: r["log_n"])
        plt.plot([r["log_n"] for r in rs],
                 [r[y] for r in rs],
                 marker="o", label=f"{bench}, arity={arity}")

    plt.yscale("log")
    plt.xlabel(r"$\log_2 n$")
    plt.ylabel(label)
    plt.grid(True, which="both", alpha=.3)
    plt.legend(fontsize=8)
    plt.tight_layout()
    plt.savefig(out / name, dpi=200)
    plt.close()