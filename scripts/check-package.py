#!/usr/bin/env python3
"""Check the standalone file inventory and local verification records."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
verification = root / "verification"
manifest = verification / "sharing-package.sha256"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--seal", action="store_true")
args = parser.parse_args()

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

subprocess.run(
    [sys.executable, "-B", str(root / "scripts/make-challenge.py"), "--check"],
    check=True,
)

subprocess.run(
    [sys.executable, "-B", str(root / "scripts/make-six-bit.py"), "--check"],
    check=True,
)

sources = json.loads((root / "source-provenance.json").read_text())
for entry in sources["paper_sources"]:
    assert digest(root / entry["archived"]) == entry["sha256"], entry
review = sources["paper_review"]
assert digest(root / review["path"]) == review["sha256"]
for line in (verification / "paper-inputs.sha256").read_text().splitlines():
    value, name = line.split("  ", 1)
    assert digest(root / name) == value, name

config = json.loads((root / "comparator.json").read_text())
assert config["theorem_names"] == [
    "TreeQRes.exact_tree_reductions", "TreeQRes.dag_reduction_sequence_bound",
    "TreeQRes.SixBit.six_bit_sharing",
]
assert sorted(config["permitted_axioms"]) == sorted(["propext", "Classical.choice", "Quot.sound"])
challenge = (root / "Challenge.lean").read_text()
assert re.findall(r"^public import (.+)$", challenge, re.M) == ["Mathlib"]
assert len(re.findall(r"^  sorry$", challenge, re.M)) == 3
assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024

files = sorted(
    f for f in root.rglob("*")
    if f.is_file() and f != manifest
    and not {".lake", ".git", "__pycache__"}.intersection(f.relative_to(root).parts)
)
for f in files:
    relative = f.relative_to(root)
    assert not f.is_symlink(), relative
    if f.suffix == ".lean":
        lines = f.read_text().splitlines()
        assert lines[0] == "module" and len(lines) <= 10000, relative
    if f.suffix == ".lean" and relative != Path("Challenge.lean"):
        code = re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code), relative
        assert all(line.rstrip() == line for line in code.splitlines()), relative

checks = {
    "build.txt": ["Build completed successfully"],
    "comparator.txt": [
        "con-ron kernel accepts the solution",
        "nanoda kernel accepts the solution",
        "Lean default kernel accepts the solution",
        "Your solution is okay!",
    ],
    "comparator-negative.txt": ["Illegal axiom detected: 'propext'"],
    "fixtures.txt": ["PASS offset fixture", "parity fixture (rho=2)"],
    "metadata.txt": ["PASS metadata against schema v0.4"],
    "sharing-baseline.txt": ["PASS 33 baseline files preserved byte-for-byte."],
    "sharing-build.txt": ["Build completed successfully"],
    "sharing-comparator.txt": [
        "con-ron kernel accepts the solution",
        "nanoda kernel accepts the solution",
        "Lean default kernel accepts the solution",
        "Your solution is okay!",
    ],
    "sharing-comparator-negative.txt": ["Illegal axiom detected: 'propext'"],
    "sharing-baseline-fixtures.txt": ["PASS offset fixture", "parity fixture (rho=2)"],
    "sharing-fixtures.txt": ["PASS DAG deduplication, distinct histories, and invalid-rule controls."],
    "sharing-witness.txt": ["294 reachable lines, 25 universal reductions."],
    "sharing-metadata.txt": ["PASS metadata against schema v0.4", "Review status: author-reviewed"],
}
for name, expected in checks.items():
    data = (verification / name).read_text()
    assert all(item in data for item in expected), name

contents = "".join(f"{digest(f)}  {f.relative_to(root)}\n" for f in files)
if args.seal:
    with manifest.open("x") as output:
        output.write(contents)
assert manifest.read_text() == contents, "The sealed inventory or file hashes differ"
print(f"PASS statement, source and review hashes, verification records, and {len(files)} package files")
