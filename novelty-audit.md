# Novelty audit

The claim is an exact minimum of universal-reduction **occurrences** in
tree-like ordinary Q-resolution, for each fixed one-universal CNF
matrix with the specified affine satisfying projection. A shortest
word for the nonzero target uses actual early coordinates, including
any pre-existing early auxiliary outputs. Their normals may be
dependent. The parameter is that word length, rather than the number of
original inputs, the number of available labels or the size of the CNF.

## Comparison with primary results

| Source | Closest established result | Scope of the comparison |
| --- | --- | --- |
| Beyersdorff, Chew and Janota, [*Extension Variables in QBF Resolution*](https://cdn.aaai.org/ocs/ws/ws0197/12612-57446-1-PB.pdf), §§2, 4 and Fig. 2 | Ordinary Q-resolution, extension placement, parity CNFs and size bounds for restricted extensions. | This is the rule and encoding antecedent. With a single universal variable, its level condition is exactly that all retained literals are early. The exact tree minimum here is for a fixed matrix and counts only reductions. The theorem does not introduce extension variables during the proof. |
| Beyersdorff, Chew and Sreenivasaiah, [*A game characterisation of tree-like Q-Resolution size*](https://eprints.whiterose.ac.uk/id/eprint/108954/18/1-s2.0-S0022000016301350-main.pdf), §§2–3, 6 | Prover–Delayer characterization of tree-like proof size and exponential size for the standard QParity family. | This is the closest antecedent for the same calculus and basic family. Their measure is total tree size. Section 2 distinguishes unary reduction from the binary branching that determines the leaves. Their bound does not identify the exact number of unary reduction nodes for arbitrary affine early coordinates. |
| Peitl, Slivovsky and Szeider, [*Proof Complexity of Fragments of Long-Distance Q-Resolution*](https://ac.tuwien.ac.at/files/tr/ac-tr-19-004.pdf), Lemma 6, Proposition 4, Theorem 4 | Decision-tree representations inside strategy extraction and an exponential size bound for tree-like long-distance Q-resolution on QParity. | This is a different rule set and a total-size lower bound. The cut soundness lemma of the present proof uses exact propositional resolution between reduction boundaries. |
| Beyersdorff, Blinkhorn, Mahajan, Peitl and Sood, [*Hard QBFs for Merge Resolution*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2020.12), Lemma 6 and Theorem 7 | Tree-like Merge Resolution can be exponentially weaker than unrestricted Merge Resolution, witnessed by QParity and the size of a parity decision tree. | Merge Resolution stores strategies in the proof. A count of queries, leaves or merge maps does not give the count of ordinary universal reductions used here. |
| Beyersdorff, Blinkhorn and Mahajan, [*Hardness Characterisations and Size-Width Lower Bounds for QBF Resolution*](https://www.imsc.res.in/~meena/papers/BBC-LICS2020.pdf), §§4.1–4.2, 5 | Conversion between oracle forms of QBF resolution and unified decision lists, including an entailment sequence that justifies reductions. | This anticipates the proof-to-strategy perspective and the propositional entailments. An ordered list maintains priority and can reuse earlier conclusions. The tree result bounds reduction occurrences after restricting this reuse. |
| Beyersdorff, Blinkhorn and Hinde, [*Size, Cost, and Capacity*](https://eccc.weizmann.ac.il/report/2017/137/), §§1, 5 | Counts universal reductions to transfer semantic cost into proof bounds. | The reduction-only metric is prior art. In this single-bit projection the number of different target values is two. The bound here uses how many actual coordinate constraints it takes to fix the target on a slice. |

## Search and assessment

The audit searched for tree-like Q-resolution, exact universal-reduction
counts, QParity with an affine dictionary, protected propositional
elimination, and bounded reuse by reduction dependencies. It checked
the above primary sources at their rule, measure and theorem
statements against the older [paper proof](sources/tree-count.md).
It also checked the statements exported by the existing [QParity
gate-depth package](https://github.com/bocowgill/qparity-gate-depth/blob/8605c8650643aa912591e5c397ff38abc3606595/Challenge.lean)
and [affine decision-list package](https://github.com/bocowgill/affine-decision-lists-superpolynomial/blob/599e0351f51eb3f8ccc76b0f2de0e702f31e654e/Challenge.lean).
Those export different statements.

The closest prior result establishes exponential tree size for the
original parity encoding. The contribution supported by this search
is the exact reduction-only minimum as a function of shortest
representation length for arbitrary fixed affine projections, with a
matching construction in the original matrix. The search did not find
that combination. This is a scoped novelty assessment, and the
review and Lean checks are separate from the priority question. The
general-DAG history inequality in the historical notes is outside the
Lean statement in this package.
