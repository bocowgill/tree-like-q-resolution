# Local verification

The single compared declaration is `TreeQRes.exact_tree_reductions`.
It proves both existence of a proof with the stated count and a lower
bound for every tree-like proof in the specified calculus.

| Check | Result |
| --- | --- |
| Independent review of the pinned paper theorem | Approved both directions. State the exact affine projection and count proof occurrences. [Report](independent-proof-review.md) |
| Primary-source novelty comparison | No matching exact affine minimum found in the checked sources. Related tree-size and reduction bounds are credited. [Audit](../novelty-audit.md) |
| Solution build | Lean 4.35.0 with warnings fatal. [Log](build.txt) |
| Challenge fidelity | Generated independently from the definition file and proof signature. One intentional theorem hole. The Challenge imports only Mathlib. |
| Theorem axiom audit | The result and audited proof dependencies use only `propext`, `Classical.choice` and `Quot.sound`. [Log](axioms.txt) |
| Comparator | Compared definitions and statement, then replayed the local export in Lean's default kernel, con-ron and NanoDa. Con-ron accepted 20,087 declarations in verified mode. [Log](comparator.txt) |
| Fixtures | Two reductions for an offset example with word length one and three reductions for the two-coordinate parity matrix. Additional controls exclude a one-reduction solution for the first example, a universal pivot, and treating a late literal as early. [Log](fixtures.txt) |
| Negative Comparator control | Empty axiom allowlist rejected the required `propext`. [Log](comparator-negative.txt) |
| Metadata | Upstream v0.4 schema, classification codes, statement name and exact axiom declarations matched. [Log](metadata.txt) |

## Verification boundary

The official sandbox needs Linux namespaces. The native sandboxed
invocation on macOS stopped at that dependency. The three-kernel
comparison used Comparator's documented trusted local export mode with
the explicitly built Challenge and Solution. This establishes local
statement and proof replay. The hosted sanitized preflight is a
separate check for a later pinned public commit. [Sandbox attempt](native-sandbox.txt)

The Lean theorem concerns tree occurrences only. The review also
checked the paper's weighted DAG-history inequality, which remains
outside the compared declarations. The retained paper sources preserve
original wording and relative references. The adapted statement and
working references are in [the research note](../research-note.md).

## Reproduction

Use the pinned Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679` and Lean 4.35.0.
Run from the standalone package directory.

~~~sh
shasum -a 256 -c verification/paper-inputs.sha256
shasum -a 256 -c verification/source-package.sha256
python3 -B scripts/make-challenge.py --check
lake --wfail build TreeQRes Solution
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Audit.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Fixtures.lean
bash scripts/verify-comparator.sh --local-exports
~~~

Bo Cowgill reviewed the result as its responsible author and maintainer.
See the [submission instructions](../SUBMIT.md) for the hosted verification
and intake steps.
