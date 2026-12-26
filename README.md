# The exact universal-reduction count in tree-like Q-resolution

**Bo Cowgill**

Let a fixed quantified CNF have one universal variable `z`. Its
early variables present affine features of a point in a finite
binary vector space. For each consistent early assignment, the
matrix can be satisfied by the late variables exactly when `z`
disagrees with a specified nonconstant affine target. If `rho` is
the fewest available early coordinates whose linear parts XOR to
the target's linear part, the minimum number of universal-reduction
occurrences in a tree-like ordinary Q-resolution refutation is
**2^(rho−1) + 1**.

The upper bound derives every clause from the same fixed matrix.
The lower bound counts occurrences, so a proof that uses a derivation
twice pays twice. This is a reduction count. The number of
propositional resolution steps, total encoded size and verification
cost are different quantities.

[Formal statement](Challenge.lean) · [Proof and conventions](research-note.md)
· [Independent paper review](verification/independent-proof-review.md)
· [Novelty audit](novelty-audit.md) · [Verification](verification/REPORT.md)

Bo Cowgill reviewed the result and is its responsible author and
maintainer. Codex was used to formalize the result in Lean.

## Verify locally

~~~sh
lake --wfail build
python3 -B scripts/make-challenge.py --check
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Audit.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Fixtures.lean
bash scripts/verify-comparator.sh
~~~

The root Challenge contains only library imports, definitions and the
statement. The intentional proof hole in Challenge is used by
Comparator to compare the statement with the proved declaration in
Solution. On macOS the local three-kernel comparison runs with trusted
local exports. See the [verification report](verification/REPORT.md)
for the exact invocation.
