# Verification of the proof-sharing extension

The candidate extends [public commit 9f3d96b](https://github.com/bocowgill/tree-like-q-resolution/tree/9f3d96b68cc1d5b784063e8bba7acee91de2b874). The original theorem and its archived review are preserved. The [public baseline report](REPORT.md) describes that release. [Preservation check](sharing-baseline.txt)

| Comparator target | Proved result |
| --- | --- |
| `TreeQRes.exact_tree_reductions` | The original exact tree-like minimum. |
| `TreeQRes.dag_reduction_sequence_bound` | The lower bound for distinct reduction histories of a valid ordinary DAG. |
| `TreeQRes.SixBit.six_bit_sharing` | Tree minimum 33 and an explicit DAG with 25 reductions on the original six-bit matrix. |

## Local checks

- The warning-free Lean 4.35.0 Solution build passed with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The independent Challenge imports Mathlib and contains the three statement placeholders. [Build output](sharing-build.txt)
- Comparator matched all three statements and replayed the proofs in Lean, con-ron and NanoDa. Con-ron accepted 20,348 declarations. The empty-allowlist control rejected a required axiom. [Replay](sharing-comparator.txt) · [Negative control](sharing-comparator-negative.txt)
- The public theorem and both additions use only `propext`, `Classical.choice` and `Quot.sound`. The audit includes the cut truth lemma, history characterization, and certificate-checker bridge. [Axiom audit](sharing-axioms.txt)
- The existing offset and two-bit fixtures passed. The new fixtures test reconvergent propositional routes, distinct reduction histories ending at a shared line, invalid backward references, a universal pivot, and a reduction retaining a late literal. The six-bit generator reproduces the committed 294-line trace byte-for-byte, and the Solution checks every line with Lean's kernel. [Baseline fixtures](sharing-baseline-fixtures.txt) · [Sharing fixtures](sharing-fixtures.txt) · [Trace regeneration](sharing-witness.txt)
- The updated metadata passed the upstream v0.4 schema, Palomar arXiv taxonomy and exact-axiom checks. The source list follows Palomar's original-result classification. [Metadata output](sharing-metadata.txt) · [Submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

## Scope and next gate

The [focused review and source comparison](../sharing-novelty.md) records the difference between tree size and the new sequence metric, and between the scalable interleaved construction and this finite certificate. The original independent review includes the paper-level weighted DAG argument. This extension adds an exact Lean definition of the finite sequence set and a proof that its recursion budget admits every valid history.

Bo Cowgill confirmed his review of the original theorem and the extension and his responsibility as author and maintainer. The expanded package records author review. Comparator replay used trusted local exports on macOS. Hosted preflight applies to the approved public commit before intake. See the [registry handoff](../SUBMIT.md).
