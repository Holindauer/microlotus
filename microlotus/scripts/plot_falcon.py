
import argparse
import csv
import json
import re
from pathlib import Path

import matplotlib.pyplot as plt


TIME_FIELDS = ("preprocess", "witness", "prove", "verify")


def to_ms(value):
    """Convert Rust-style duration strings to milliseconds."""
    s = str(value).strip().replace("μs", "µs")
    m = re.fullmatch(r"([\d.]+)\s*(ns|us|µs|ms|s)", s)
    if not m:
        raise ValueError(f"unsupported duration: {value!r}")

    number = float(m.group(1))
    unit = m.group(2)

    return number * {
        "ns": 1e-6,
        "us": 1e-3,
        "µs": 1e-3,
        "ms": 1.0,
        "s": 1e3,
    }[unit]


def load_rows(path):
    """Read Falcon JSON rows from a noisy Cargo log."""
    rows = []

    for raw_line in Path(path).read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line.startswith("{"):
            continue

        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            continue

        if row.get("bench") != "falcon_multisig":
            continue

        missing = [
            key
            for key in (
                "threads",
                "tower",
                "num_signers",
                *TIME_FIELDS,
                "proof_bytes",
                "proof_bytes_zipped",
            )
            if key not in row
        ]
        if missing:
            raise ValueError(f"benchmark row is missing {missing}: {row}")

        row["tower"] = str(row["tower"])

        for field in TIME_FIELDS:
            row[field + "_ms"] = to_ms(row[field])

        row["proof_mb"] = row["proof_bytes"] / 1e6
        row["proof_zipped_mb"] = row["proof_bytes_zipped"] / 1e6
        row["proof_mib"] = row["proof_bytes"] / (1024 * 1024)
        row["proof_zipped_mib"] = row["proof_bytes_zipped"] / (1024 * 1024)
        row["prove_throughput"] = (
            row["num_signers"] / (row["prove_ms"] / 1000.0)
        )
        row["verify_throughput"] = (
            row["num_signers"] / (row["verify_ms"] / 1000.0)
        )

        rows.append(row)

    rows.sort(key=lambda r: (r["threads"], r["tower"], r["num_signers"]))

    if not rows:
        raise SystemExit(f"No falcon_multisig JSON rows found in {path}")

    return rows


def series_label(threads, tower):
    return f"{threads}, tower {tower}"


def group_by_series(rows):
    groups = {}
    for row in rows:
        groups.setdefault((row["threads"], row["tower"]), []).append(row)

    for group in groups.values():
        group.sort(key=lambda r: r["num_signers"])

    return groups


def save_csv(rows, path):
    fields = [
        "bench",
        "threads",
        "tower",
        "ring_degree",
        "num_signers",
        "preprocess_ms",
        "witness_ms",
        "prove_ms",
        "verify_ms",
        "prove_throughput",
        "verify_throughput",
        "proof_bytes",
        "proof_bytes_zipped",
        "proof_mb",
        "proof_zipped_mb",
        "proof_mib",
        "proof_zipped_mib",
    ]

    with open(path, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


THREAD_CAPTION = {
    "multi-threaded": "Multi-threaded",
    "single-threaded": "Single-threaded",
}

THREAD_LABEL = {
    "multi-threaded": "mt",
    "single-threaded": "st",
}


def save_latex(rows, path):
    """Write one paper table per (thread mode, tower) pair."""
    groups = group_by_series(rows)
    keys = sorted(
        groups,
        key=lambda k: (
            0 if k[0] == "multi-threaded" else 1,
            -int(k[1]),
        ),
    )

    parts = []
    for threads, tower in keys:
        group = groups[(threads, tower)]
        thread_caption = THREAD_CAPTION.get(threads, threads)
        label = f"tab:falcon-{THREAD_LABEL.get(threads, threads)}-tower{tower}"
        lines = [
            "\\begin{table}[H]",
            "\\centering",
            "\\small",
            "\\begin{tabular}{lrrrrrr}",
            "    \\toprule",
            r"    Tower & $\log_2 N$ & Witness (ms) & Prove (ms) & Verify (ms) "
            r"& Proof (MB) & Zipped (MB) \\",
            "    \\midrule",
        ]
        for r in group:
            lines.append(
                f"    {r['tower']} & "
                f"{r['num_signers'].bit_length() - 1} & "
                f"{r['witness_ms']:.2f} & "
                f"{r['prove_ms']:.2f} & "
                f"{r['verify_ms']:.2f} & "
                f"{r['proof_mb']:.3f} & "
                f"{r['proof_zipped_mb']:.3f} \\\\"
            )
        lines.extend(
            [
                "    \\bottomrule",
                "\\end{tabular}",
                f"\\caption{{{thread_caption} Falcon aggregation over the "
                f"degree-${tower}$ odd-prime tower of $\\field_{{12289}}$. "
                r"$\log_2 N$ is the logarithm of the number of aggregated "
                r"signatures.}",
                f"\\label{{{label}}}",
                "\\end{table}",
            ]
        )
        parts.append("\n".join(lines))

    Path(path).write_text("\n\n".join(parts) + "\n", encoding="utf-8")


def style_x_axis():
    plt.xscale("log", base=2)
    plt.xlabel("Number of signers")
    plt.grid(True, which="both", alpha=0.25)


def save_metric_plot(groups, field, ylabel, title, output, log_y=True):
    plt.figure(figsize=(8, 5))

    for (threads, tower), rows in sorted(groups.items()):
        plt.plot(
            [r["num_signers"] for r in rows],
            [r[field] for r in rows],
            marker="o",
            label=series_label(threads, tower),
        )

    style_x_axis()
    if log_y:
        plt.yscale("log")

    plt.ylabel(ylabel)
    plt.title(title)
    plt.legend()
    plt.tight_layout()
    plt.savefig(output, dpi=200)
    plt.close()


def save_proof_size_plot(groups, output):
    # Proof size depends on the tower, not the thread mode.
    by_key = {}
    for (_threads, tower), rows in groups.items():
        for r in rows:
            by_key.setdefault((tower, r["num_signers"]), r)

    plt.figure(figsize=(8, 5))
    towers = sorted({tower for tower, _ in by_key})
    for tower in towers:
        rows = [by_key[k] for k in sorted(by_key) if k[0] == tower]
        plt.plot(
            [r["num_signers"] for r in rows],
            [r["proof_mb"] for r in rows],
            marker="o",
            label=f"raw, tower {tower}",
        )
        plt.plot(
            [r["num_signers"] for r in rows],
            [r["proof_zipped_mb"] for r in rows],
            marker="o",
            label=f"zipped, tower {tower}",
        )

    style_x_axis()
    plt.ylabel("Proof size (MB)")
    plt.title("Falcon aggregation proof size")
    plt.legend()
    plt.tight_layout()
    plt.savefig(output, dpi=200)
    plt.close()


def save_speedup(groups, output):
    towers = sorted({tower for _, tower in groups})
    plotted = False

    plt.figure(figsize=(8, 5))
    for tower in towers:
        single = {
            r["num_signers"]: r["prove_ms"]
            for r in groups.get(("single-threaded", tower), [])
        }
        multi = {
            r["num_signers"]: r["prove_ms"]
            for r in groups.get(("multi-threaded", tower), [])
        }

        xs = sorted(set(single) & set(multi))
        if not xs:
            continue

        plotted = True
        ys = [single[n] / multi[n] for n in xs]
        plt.plot(xs, ys, marker="o", label=f"tower {tower}")

    if not plotted:
        plt.close()
        return

    style_x_axis()
    plt.ylabel("Prove speedup (single / multi)")
    plt.title("Falcon aggregation proving speedup")
    if len(towers) > 1:
        plt.legend()
    plt.tight_layout()
    plt.savefig(output, dpi=200)
    plt.close()


def save_stage_plot(groups, output):
    preferred = [
        key
        for key in sorted(groups)
        if key[0] == "multi-threaded"
    ]
    if not preferred:
        preferred = sorted(groups)
    if not preferred:
        return

    plt.figure(figsize=(8, 5))

    for threads, tower in preferred:
        rows = groups[(threads, tower)]
        suffix = f" ({series_label(threads, tower)})" if len(preferred) > 1 else ""
        for field, name in (
            ("preprocess_ms", "Preprocess"),
            ("witness_ms", "Witness"),
            ("prove_ms", "Prove"),
            ("verify_ms", "Verify"),
        ):
            plt.plot(
                [r["num_signers"] for r in rows],
                [r[field] for r in rows],
                marker="o",
                label=f"{name}{suffix}",
            )

    style_x_axis()
    plt.yscale("log")
    plt.ylabel("Time (ms)")
    title_series = preferred[0]
    if len(preferred) == 1:
        plt.title(f"{series_label(*title_series)} Falcon stage timings")
    else:
        plt.title("Falcon stage timings")
    plt.legend()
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
        help="Cargo benchmark log (default: bench_falcon.log)",
    )
    parser.add_argument(
        "--out",
        default="falcon_plots",
        help="output directory (default: falcon_plots)",
    )
    args = parser.parse_args()

    rows = load_rows(args.log)
    groups = group_by_series(rows)

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    save_csv(rows, out / "falcon_bench.csv")
    save_latex(rows, out / "falcon_bench.tex")

    for field, ylabel, title, filename in (
        (
            "preprocess_ms",
            "Time (ms)",
            "Falcon aggregation preprocess time",
            "falcon_preprocess.png",
        ),
        (
            "witness_ms",
            "Time (ms)",
            "Falcon aggregation witness time",
            "falcon_witness.png",
        ),
        (
            "prove_ms",
            "Time (ms)",
            "Falcon aggregation prove time",
            "falcon_prove.png",
        ),
        (
            "verify_ms",
            "Time (ms)",
            "Falcon aggregation verify time",
            "falcon_verify.png",
        ),
        (
            "prove_throughput",
            "Signatures / second",
            "Falcon aggregation prover throughput",
            "falcon_prove_throughput.png",
        ),
    ):
        save_metric_plot(
            groups, field, ylabel, title, out / filename, log_y=True
        )

    save_proof_size_plot(groups, out / "falcon_proof_size.png")
    save_speedup(groups, out / "falcon_prove_speedup.png")
    save_stage_plot(groups, out / "falcon_stage_timings.png")

    print(f"loaded {len(rows)} benchmark rows")
    print(f"wrote plots/tables to {out}/")


if __name__ == "__main__":
    main()
