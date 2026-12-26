#!/usr/bin/env python3
"""Assemble an independent Challenge from model definitions and theorem signatures."""

import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
models = root / "TreeQRes"


def model(name):
    source = (models / f"{name}.lean").read_text()
    start = source.index("@[expose]")
    return source[start:].rstrip()


def declaration(file, name, namespace):
    text = (models / f"{file}.lean").read_text()
    start = text.index(f"theorem {name}")
    stop = text.index(" :=\n" if name == "six_bit_sharing" else " := by", start)
    signature = text[start:stop]
    return f"namespace {namespace}\n\n{signature} := by\n  sorry\n\nend {namespace}"


parts = [
    "module\n\npublic import Mathlib",
    model("Definitions"),
    model("DAGDefinitions"),
    model("SixBitProblem"),
    declaration("Exact", "exact_tree_reductions", "TreeQRes"),
    declaration("DAGCounting", "dag_reduction_sequence_bound", "TreeQRes"),
    declaration("SixBit", "six_bit_sharing", "TreeQRes.SixBit"),
]
assembled = "\n\n".join(parts) + "\n"
if args.check:
    assert (root / "Challenge.lean").read_text() == assembled
else:
    (root / "Challenge.lean").write_text(assembled)
