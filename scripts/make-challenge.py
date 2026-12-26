#!/usr/bin/env python3
"""Assemble an independent Challenge from definitions and the exact signature."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
definitions = (root / "TreeQRes/Definitions.lean").read_text()
signature = (root / "TreeQRes/Exact.lean").read_text()
start = signature.index("/-- The shortest available affine word")
end = signature.index(" := by", start)
assembled = (definitions.removesuffix("end TreeQRes\n") +
             "\n" + signature[start:end] + " := by\n  sorry\n\nend TreeQRes\n")
if args.check:
    assert (root / "Challenge.lean").read_text() == assembled
else:
    (root / "Challenge.lean").write_text(assembled)
