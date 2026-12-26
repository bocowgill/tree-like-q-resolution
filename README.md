# Universal-reduction counts and proof sharing in ordinary Q-resolution

**Bo Cowgill**

Fix a quantified CNF with one universal variable and an exact affine satisfying projection. Let $\rho$ be the minimum number of available early coordinate forms whose linear parts sum to the nonzero target normal.

- The minimum number of universal reductions in a tree-like ordinary Q-resolution refutation is $2^{\rho-1}+1$.
- Any ordinary refutation DAG has at least $2^{\rho-1}+1$ distinct backward reduction sequences after contracting purely propositional routes.
- On the original six-bit QParity matrix, a tree requires at least 33 reductions and attains 33. A checked DAG on the same matrix uses 25. The 25 is an attained count.

[Formal statements](Challenge.lean) · [Tree proof conventions](research-note.md) · [DAG and six-bit construction](SHARING.md) · [Novelty check](sharing-novelty.md) · [Verification](verification/SHARING-REPORT.md)

Bo Cowgill reviewed the original tree-count theorem and the proof-sharing extension and is their responsible author and maintainer. Codex was used for the Lean formalization and local verification.

## Verify locally

~~~sh
lake --wfail build
python3 -B scripts/make-challenge.py --check
python3 -B scripts/make-six-bit.py --check
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Audit.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Fixtures.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/SharingFixtures.lean
bash scripts/verify-comparator.sh --local-exports
~~~

The Challenge imports Mathlib and gives the exact statements. Comparator matches them to the Solution proofs. On macOS the local replay uses trusted local exports.
