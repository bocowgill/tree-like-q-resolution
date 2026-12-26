# Focused review and novelty check for the sharing extension

## Exact scope

The extension adds a general lower bound on distinct backward reduction sequences and an explicit six-bit comparison on the original QParity matrix. The public baseline already formalized the tree minimum. Its [independent review](verification/independent-proof-review.md) also examined the paper-level DAG inequality. The new Lean proofs and six-bit certificate received local verification for this extension.

The earliest fidelity issue is reconvergence. Joining the two dependency subtrees of a resolution would count a single reduction twice when two purely propositional routes reach it. The new first-cut construction takes a set union of reduction line identities. It then keeps separate ordered histories with distinct reduction prefixes. The [fixtures](scripts/SharingFixtures.lean) exercise both cases. The formal chain characterization establishes that the fuel bound exhausts all histories.

The second issue is comparing different matrices. The earlier scalable interleaved construction allowed paid late XOR helpers. For six bits, propositional elimination suffices to check the 25-reduction witness directly on the original XOR chain. The tree lower and upper bounds use that same matrix, with no new extension gates. Total-size bounds and DAG optimality are separate claims.

## Primary comparisons

- **Beyersdorff, Chew and Janota, STACS 2015.** Figure 2 gives the source rule convention and Section 4 introduces QParity and proves exponential size hardness. The six-bit formula instantiates their XOR chain and final inequality. The contribution of the witness is the checked reduction-count comparison for that matrix. [Primary paper](https://doi.org/10.4230/LIPIcs.STACS.2015.76)
- **Beyersdorff, Chew and Sreenivasaiah, JCSS 2019.** Their Prover–Delayer characterization and parity application concern total size of ordinary tree-like refutations. The relevant comparison here is the exact universal-reduction metric for the affine projection and the weighted histories of reductions in a DAG. [Primary paper, Sections 2–3 and 6](https://eprints.whiterose.ac.uk/id/eprint/108954/18/1-s2.0-S0022000016301350-main.pdf)
- **Peitl, Slivovsky and Szeider, SAT 2019.** Lemma 6, Proposition 4 and Theorem 4 extract strategy representations and use parity for a lower bound in tree-like long-distance Q-resolution. The present proof contracts segments of ordinary existential-pivot resolution and counts only reduction line identities. [Primary paper](https://ac.tuwien.ac.at/files/tr/ac-tr-19-004.pdf)
- **Beyersdorff, Blinkhorn and Mahajan, LICS 2020.** Section 4.2 uses sequential entailment under earlier reduction conclusions to reconstruct proofs from decision lists in the oracle system. That is directly related to the construction of the trace. The finite executable witness implements its entailments with actual ordinary resolution steps. [Primary paper, Definition 4.8 and Lemma 4.9](https://www.imsc.res.in/~meena/papers/BBC-LICS2020.pdf)
- **Beyersdorff, Blinkhorn, Mahajan, Peitl and Sood, Hard QBFs for Merge Resolution.** Lemma 6, Proposition 7 and Theorem 8 transfer decision-tree hardness for parity to tree-like Merge Resolution. Its nodes and system differ from the counted reduction histories in ordinary Q-resolution. [Primary report](https://eccc.weizmann.ac.il/report/2020/188/)

The targeted check found close prior results on tree size, QParity, and decision-list reconstruction. It found no matching count of distinct next-reduction sequences for the fixed affine projection or an exact published 25-versus-33 comparison on the original matrix. Priority remains provisional. The six-bit trace is a finite witness for the sharing effect.
