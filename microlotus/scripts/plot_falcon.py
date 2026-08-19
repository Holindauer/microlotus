#!/usr/bin/env python3

import argparse
import json
from pathlib import Path

import matplotlib.pyplot as plt


TIME_FIELDS = ["preprocess", "witness", "commit", "prove", "verify"]


def parse_time_ms(value):
    """Convert strings like 117.4ms, 1.49s, 102us, or 102µs to milliseconds."""
    s = str(value).strip()
    if s.endswith("ms"):
        return float(s[:-2])
    if s.endswith("µs") or s.endswith("us"):
        return float(s[:-2]) / 1000.0
    if s.endswith("s"):
        return float(s[:-1]) * 1000.0
    raise ValueError(f"unknown time unit: {value}")


def load_rows(path):
    rows = []

    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()

            # Ignore headings, cargo output, blank lines, etc.
            if not line.startswith("{"):
                continue

            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue

            if row.get("bench") != "falcon_multisig":
                continue

            for field in TIME_FIELDS:
                row[field + "_ms"] = parse_time_ms(row[field])

            rows.append(row)

    rows.sort(key=lambda r: (r["threads"], r["num_signers"]))
    return rows


def grouped(rows):
    groups = {}
    for row in rows:
        groups.setdefault(row["threads"], []).append(row)

    for values in groups.values():
        values.sort(key=lambda r: r["num_signers"])

    return groups


def save_metric_plot(groups, field, ylabel, title, output, log_y=True):
    plt.figure(figsize=(8, 5))

    for threads, rows in sorted(groups.items()):
        x = [r["num_signers"] for r in rows]
        y = [r[field] for r in rows]
        plt.plot(x, y, marker="o", label=threads)

    plt.xscale("log", base=2)
    if log_y:
        plt.yscale("log")

    plt.xlabel("Number of signers")
    plt.ylabel(ylabel)
    plt.title(title)
    plt.grid(True, which="both", alpha=0.25)
    plt.legend()
    plt.tight_layout()
    plt.savefig(output, dpi=200)
    plt.close()


def save_proof_size_plot(groups, field, title, output):
    plt.figure(figsize=(8, 5))

    for threads, rows in sorted(groups.items()):
        x = [r["num_signers"] for r in rows]
        y = [r[field] / (1024 * 1024) for r in rows]
        plt.plot(x, y, marker="o", label=threads)

    plt.xscale("log", base=2)
    plt.xlabel("Number of signers")
    plt.ylabel("Proof size (MiB)")
    plt.title(title)
    plt.grid(True, which="both", alpha=0.25)
    plt.legend()
    plt.tight_layout()
    plt.savefig(output, dpi=200)
    plt.close()


def save_prove_speedup(groups, output):
    single = {
        r["num_signers"]: r["prove_ms"]
        for r in groups.get("single-threaded", [])
    }
    multi = {
        r["num_signers"]: r["prove_ms"]
        for r in groups.get("multi-threaded", [])
    }

    xs = sorted(set(single) & set(multi))
    if not xs:
        return

    speedups = [single[n] / multi[n] for n in xs]

    plt.figure(figsize=(8, 5))
    plt.plot(xs, speedups, marker="o")
    plt.xscale("log", base=2)
    plt.xlabel("Number of signers")
    plt.ylabel("Prove speedup (single / multi)")
    plt.title("Falcon aggregation proving speedup")
    plt.grid(True, which="both", alpha=0.25)
    plt.tight_layout()
    plt.savefig(output, dpi=200)
    plt.close()


def main():
    parser = argparse.ArgumentParser(
        description="Plot Falcon aggregation benchmark results."
    )
    parser.add_argument(
        "log",
        nargs="?",
        default="bench_falcon.log",
        help="benchmark log file (default: bench_falcon.log)",
    )
    parser.add_argument(
        "--out",
        default="falcon_plots",
        help="output directory (default: falcon_plots)",
    )
    args = parser.parse_args()

    rows = load_rows(args.log)
    if not rows:
        raise SystemExit(f"No falcon_multisig JSON rows found in {args.log}")

    groups = grouped(rows)

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    plots = [
        ("preprocess_ms", "Time (ms)", "Falcon aggregation preprocess time", "falcon_preprocess.png"),
        ("witness_ms", "Time (ms)", "Falcon aggregation witness time", "falcon_witness.png"),
        ("commit_ms", "Time (ms)", "Falcon aggregation commit time", "falcon_commit.png"),
        ("prove_ms", "Time (ms)", "Falcon aggregation prove time", "falcon_prove.png"),
        ("verify_ms", "Time (ms)", "Falcon aggregation verify time", "falcon_verify.png"),
    ]

    for field, ylabel, title, filename in plots:
        save_metric_plot(groups, field, ylabel, title, out / filename, log_y=True)

    save_proof_size_plot(
        groups,
        "proof_bytes",
        "Falcon aggregation proof size",
        out / "falcon_proof_size.png",
    )

    save_proof_size_plot(
        groups,
        "proof_bytes_zipped",
        "Falcon aggregation zipped proof size",
        out / "falcon_proof_size_zipped.png",
    )

    save_prove_speedup(
        groups,
        out / "falcon_prove_speedup.png",
    )

    print(f"wrote plots to {out}/")


if __name__ == "__main__":
    main()