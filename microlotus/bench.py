import json
import pandas as pd
from typing import Callable, Dict, List, Tuple

def _pivot(df: pd.DataFrame, index_cols: List[str]) -> pd.DataFrame:
    if df.empty:
        return df
    missing_cols = [c for c in index_cols if c not in df.columns]
    if missing_cols:
        return pd.DataFrame()
    part = df[index_cols + ["func", "ns"]].dropna(subset=index_cols)
    if part.empty:
        return pd.DataFrame()
    wide = (part.pivot_table(index=index_cols, columns="func", values="ns", aggfunc="first").reset_index())
    wide.columns.name = None
    meta = list(index_cols)
    func_cols = sorted([c for c in wide.columns if c not in meta])
    return wide[meta + func_cols].sort_values(index_cols).reset_index(drop=True)


def _load_jsonl(path: str):
    with open(path, encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            obj = json.loads(line)
            if obj.get("reason") == "benchmark-complete":
                yield obj


SuiteParser = Callable[[List[str]], Tuple[bool, Dict[str, object]]]

def parse_with_registry(path: str, parsers: Dict[str, Tuple[SuiteParser, List[str]]], stat: str = "mean") -> pd.DataFrame:
    rows = []
    for obj in _load_jsonl(path):
        bench_id = obj["id"]
        if "/" not in bench_id:
            continue
        group, func = bench_id.rsplit("/", 1)

        func = func.replace(" ", "_")
        tokens = group.split("_")

        matched = False
        for suite_name, (parser_fn, _index_cols) in parsers.items():
            ok, keys = parser_fn(tokens)
            if ok:
                rows.append({**keys, "func": func, "ns": obj[stat]["estimate"]})
                matched = True
                break
        if not matched:
            pass

    if not rows:
        return pd.DataFrame()

    df = pd.DataFrame(rows)

    for col in ("log2n", "num_gates", "shout_d", "log_n"):
        if col in df.columns:
            df[col] = pd.to_numeric(df[col], downcast="integer")

    tables = []
    for suite_name, (_parser_fn, index_cols) in parsers.items():
        part = df[df["suite"] == suite_name].copy()
        if not part.empty:
            tables.append(_pivot(part, index_cols))
    return pd.concat(tables, ignore_index=True) if tables else pd.DataFrame()


def pcs_parser(tokens: List[str]) -> Tuple[bool, Dict[str, object]]:
    if not tokens or tokens[0] not in {"fri", "basefold"}:
        return False, {}

    if tokens[0] == "fri":
        if len(tokens) < 2 or tokens[1] != "binius":
            return False, {}
        suite = "fri_binius"
        field_start = 2
    else:
        suite = "basefold"
        field_start = 1

    if "log" in tokens:
        log_idx = tokens.index("log")
    elif "logn" in tokens:
        log_idx = tokens.index("logn")
    else:
        return False, {}

    log2n = int(tokens[-1])
    field = "_".join(tokens[field_start:log_idx]) or ""
    return True, {"suite": suite, "field": field, "log2n": log2n}


def packed_sumcheck_parser(tokens: List[str]) -> Tuple[bool, Dict[str, object]]:
    if len(tokens) < 4 or tokens[0] != "packed" or tokens[1] != "sumcheck":
        return False, {}
    direction = tokens[2]
    log2n = int(tokens[3].split("^", 1)[1])  
    return True, {"suite": "packed_sumcheck", "direction": direction, "log2n": log2n}


def snark_parser(tokens: List[str]) -> Tuple[bool, Dict[str, object]]:
    if not tokens or tokens[0] != "snark":
        return False, {}
    gates_idx = tokens.index("gates")
    backend = "_".join(tokens[1:gates_idx]) or ""
    if len(tokens) < gates_idx + 7:
        return False, {}
    num_gates = int(tokens[gates_idx + 3])
    shout_d   = int(tokens[gates_idx + 6])
    return True, {"suite": "snark", "backend": backend, "num_gates": num_gates, "shout_d": shout_d}

def interleaved_zerocheck_fri_parser(tokens: List[str]) -> Tuple[bool, Dict[str, object]]:
    if len(tokens) < 6 or tokens[0:3] != ["interleaved", "zerocheck", "fri"]:
        return False, {}
    direction = tokens[3]
    log2n = int(tokens[-1])
    return True, {"suite": "interleaved_zerocheck_fri", "direction": direction, "log2n": log2n}

def zerocheck_basefold_parser(tokens: List[str]) -> Tuple[bool, Dict[str, object]]:
    if len(tokens) < 5 or tokens[0:2] != ["zerocheck", "basefold"]:
        return False, {}
    direction = tokens[2]
    log2n = int(tokens[-1])
    return True, {"suite": "zerocheck_basefold", "direction": direction, "log2n": log2n}

def bivariate_mlecheck_parser(tokens: List[str]) -> Tuple[bool, Dict[str, object]]:
    if len(tokens) < 5 or tokens[0] != "bivariate" or tokens[1] != "mlecheck":
        return False, {}
    suite = "bivariate_mlecheck"
    direction = tokens[-2]
    last_tok = tokens[-1]

    if "^" in last_tok:
        log2n = int(last_tok.split("^", 1)[1])
    else:
        log2n = int(last_tok)

    field = "_".join(tokens[2:-2]) or ""
    return True, {"suite": suite, "field": field, "direction": direction, "log2n": log2n}


PARSERS: Dict[str, Tuple[SuiteParser, List[str]]] = {
    "packed_sumcheck": (packed_sumcheck_parser, ["suite", "direction", "log2n"]),
    "snark": (snark_parser, ["suite", "backend", "num_gates", "shout_d"]),
    "interleaved_zerocheck_fri": (interleaved_zerocheck_fri_parser, ["suite", "direction", "log2n"]),
    "zerocheck_basefold": (zerocheck_basefold_parser, ["suite", "direction", "log2n"]),
    "bivariate_mlecheck": (bivariate_mlecheck_parser, ["suite", "field", "direction", "log2n"]),
    "fri_binius": (pcs_parser, ["suite", "field", "log2n"]),
    "basefold":   (pcs_parser, ["suite", "field", "log2n"]),
}

def parse_any(path: str, stat: str = "mean") -> pd.DataFrame:
    return parse_with_registry(path, PARSERS, stat=stat)

def print_dataframe_markdown(df: pd.DataFrame) -> None:
    print("\n", df.to_markdown(index=False))

if __name__ == "__main__":
    print_dataframe_markdown(parse_any("pcs.jsonl"))
    print_dataframe_markdown(parse_any("bivariate_mlecheck.jsonl"))
    print_dataframe_markdown(parse_any("packed_sumcheck.jsonl"))
    print_dataframe_markdown(parse_any("interleaved_zerocheck_fri.jsonl"))
    print_dataframe_markdown(parse_any("zerocheck_basefold.jsonl"))
    print_dataframe_markdown(parse_any("snark.jsonl"))