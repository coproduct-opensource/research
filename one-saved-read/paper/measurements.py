"""Recompute every number in Table 1 from the archived samples."""
import csv
from pathlib import Path
from statistics import median

DATA = Path(__file__).resolve().parents[1] / "audit" / "stable"
SETTINGS = [(n, k) for n in [64, 256, 1024, 4096] for k in sorted({1, 4, 16, 64, n})]
VARIANTS = ["interval", "links"]


def counts(n, k):
    probes = n * (n // k)
    return probes, 7*n + 22*probes, 7*n + 6*probes


def results(path):
    with path.open(newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    order = [(n, k, v) for n,k in SETTINGS for v in VARIANTS]
    if [(int(r["n"]), int(r["k"]), r["variant"]) for r in rows] != order:
        raise ValueError(f"unexpected cases in {path}")
    out = {}
    for row, key in zip(rows, order):
        n,k,_ = key
        billed = tuple(int(row[col]) for col in ["probes", "work", "rounds"])
        if billed != counts(n, k):
            raise ValueError(f"wrong charge in {path} at {key}")
        ns = [int(s) for s in row["samples_ns"].split()]
        if len(ns) != 11 or min(ns) <= 0 or median(ns) != int(row["median_ns"]):
            raise ValueError(f"bad samples in {path} at {key}")
        out[key] = median(ns)
    return out


def summary():
    runs = [results(DATA / f"{i}.csv") for i in range(1,6)]
    ratios = [r[n,k,"links"] / r[n,k,"interval"] for r in runs for n,k in SETTINGS]
    if len(ratios) != 95 or min(ratios) <= 1:
        raise ValueError("the stated 95 wins for interval scan do not follow")
    table = []
    for n,k in SETTINGS:
        if n != 4096:
            continue
        tally = [f"{i:,}" for i in (k, *counts(n,k))]
        times = [f"{median(r[n,k,v] for r in runs)/1000:,.3f}" for v in VARIANTS]
        table.append(tally + times)
    return table, f"{median(ratios):.2f}"
