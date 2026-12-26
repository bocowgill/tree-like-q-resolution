# Minimum universal-reduction count and relative decision lists

Theoretical reconstruction, 2026-10-03. This is a count-exact specialization of known decision-list/entailment-sequence machinery, with strict ordinary Q-resolution details supplied below. It is not a novelty claim, an independently approved result, or a Lean-checked theorem. No polynomial bound on full proof size is asserted.

## Exact claim, source overlap, and dependency use

Let \(E,T\) be disjoint finite sets of Boolean variables, and let \(z\) be a further variable. Fix the prefix \(\exists E\,\forall z\,\exists T\) and a finite CNF

\[
M(E,z,T)\triangleq D(E)\wedge H(E,z,T),
\]

whose clauses are non-tautological. The clauses of \(D\) are actual matrix clauses, not merely semantically inferred domain constraints. Set

\[
A\triangleq\{a\in\{0,1\}^{E}:D(a)=1\},
\]

and let \(f:A\to\{0,1\}\) satisfy, for every \(a\in A\) and \(b\in\{0,1\}\),

\[
\exists t\in\{0,1\}^{T}\; M(a,b,t)=1
\quad\Longleftrightarrow\quad b\ne f(a).
\tag{F}
\]

For \(a\notin A\), \(M(a,b,t)=0\) for every \(b,t\), because \(D\) is a matrix conjunct. This states the requested functional projection without evaluating the partial-domain function \(f\) outside its domain.

A **covering relative conjunction decision list** is a finite sequence
\(\mathcal L=((\tau_1,c_1),\ldots,(\tau_h,c_h))\), where each \(\tau_i\) is a conjunction of literals of \(E\), containing no complementary pair, and \(c_i\in\{0,1\}\). It must satisfy:

1. Every \(a\in A\) satisfies at least one test \(\tau_i\).
2. At the first such index \(i\), \(c_i=f(a)\).

The empty conjunction is allowed and counts as a test. There is **no uncounted default**. Behavior outside \(A\) is unrestricted. Contradictory tests would never trigger and may be deleted, so excluding them does not affect a minimum. Let \(\operatorname{DL}_A(f)\) be the minimum number \(h\) of tests. If \(A=\varnothing\), the empty list is allowed and the minimum is zero.

Let \(\operatorname{UR}(M)\) be the minimum number of universal-reduction inferences in any finite ordinary Q-resolution refutation of this fixed PCNF. Initial clauses are matrix clauses; resolutions have existential pivots and non-tautological exact resolvents; a reduction deletes a \(z\)-literal only when every retained literal belongs to \(E\). Weakening and new extension variables are forbidden. Propositional derivations may be arbitrarily large but must be finite.

**Claim.** Both minima exist and

\[
\boxed{\operatorname{UR}(M)=\operatorname{DL}_A(f).}
\tag{C}
\]

The source overlap is substantial. Beyersdorff–Blinkhorn–Mahajan, *Hardness Characterisations and Size-Width Lower Bounds for QBF Resolution*, LICS 2020, Theorem 4.2 characterizes the bounded-alternation oracle system \(\mathrm{QU}^{\mathrm{NP}}\text{-Res}\) by unified decision lists. Definition 4.8 and Lemma 4.9 give the sequential entailments used by the converse; their single-universal-block case has one entailment clause per list term. Theorem 4.10 converts these into oracle refutations. Here each entailment is expanded into finite ordinary existential-pivot resolution, with no bound on the expansion, and weakening is removed without increasing the counted reductions. Equality (C), under the relative-domain and counted-test conventions above, is presented as a precise corollary/reconstruction of that mechanism, not as a new characterization. [Primary paper, §§4.1–4.2](https://www.imsc.res.in/~meena/papers/BBC-LICS2020.pdf).

Dependency use: (C) identifies the exact reduction-count parameter for the fixed early-feature encodings in W005 and can inform PR10/PR11 comparisons. It does not identify total line complexity, gate complexity, or byte complexity. No direct chess-root edge and no reliance on W004 cost claims are present. The earliest substantive obstruction to a **size** characterization is the potentially large ordinary propositional derivation of an entailment clause. The count-only claim below does not require that obstruction to be resolved.

## 1. Extract a covering list with one test per reduction

Let \(\pi\) be an ordinary Q-resolution refutation with \(r\) universal reductions. In proof order, write their parents and conclusions as

\[
C_i\vee\ell_i\ \longmapsto\ C_i
\qquad(1\le i\le r),
\]

where \(\ell_i\) is a literal of \(z\). By legality of reduction, \(C_i\) contains only early literals. Let \(\tau_i\triangleq\bigwedge_{u\in C_i}\neg u\), and let \(c_i\) be the value of \(z\) that falsifies \(\ell_i\). Since clauses are non-tautological, the resulting conjunctions have no complementary pair.

Fix \(a\in A\). Suppose first that some test triggers and \(i\) is the first such index. If \(c_i\ne f(a)\), condition (F) gives a late assignment \(t\) satisfying \(M(a,c_i,t)\). Every proof line strictly before reduction \(i\) is true under this total assignment: initial lines are true; resolutions preserve truth; and an earlier reduction conclusion \(C_j\) is true because its test did not trigger at \(a\). This induction includes the parent \(C_i\vee\ell_i\). But its first part is false because \(\tau_i(a)=1\), and its \(z\)-literal is false by the definition of \(c_i\). This contradiction proves \(c_i=f(a)\).

If no test triggers at \(a\), choose a late assignment satisfying \(M(a,1-f(a),t)\), again using (F). The same induction applies to the entire refutation, since every reduction conclusion is true. It would make the final empty clause true, a contradiction. Hence the tests cover \(A\). No default has been added: the extracted list has exactly \(r\) entries and satisfies the required relative semantics. Therefore

\[
\operatorname{DL}_A(f)\le r.
\tag{4}
\]

This argument also shows why coverage is stronger than merely appending a default to a partial extraction. The last test need not be the constant-true test; coverage is required only on \(A\).

## 2. Propositional subclause derivation with protected variables

We prove the completeness fact needed for the converse, including the pivot restriction.

**Lemma.** Let \(G\) be a finite non-tautological CNF and \(B\) a non-tautological clause. If \(G\models B\), then some clause \(B'\subseteq B\) has a finite resolution derivation from \(G\), using only pivots in
\(\operatorname{vars}(G)\setminus\operatorname{vars}(B)\). Every derived clause is non-tautological, and no weakening or new variable is used.

**Proof.** We first justify one Davis–Putnam elimination step. To eliminate a variable \(v\), write all clauses containing \(v\) as \(v\vee A\), all clauses containing \(\neg v\) as \(\neg v\vee B_0\), and retain all clauses not mentioning \(v\). Add every non-tautological resolvent \(A\vee B_0\), then remove the clauses mentioning \(v\) from the working CNF. Each added clause is derived by one permitted non-tautological resolution on \(v\); the removed clauses remain available as historical proof lines.

For any assignment \(\sigma\) of the remaining variables, a satisfying extension to \(v\) implies satisfaction of the retained clauses and all resolvents, by propositional soundness. Conversely, suppose \(\sigma\) satisfies the new working CNF. If every positive-clause remainder \(A\) is true, set \(v=0\); then every positive clause is true through its remainder and every negative clause through \(\neg v\). If some positive remainder \(A\) is false, set \(v=1\). Every negative remainder \(B_0\) must then be true: otherwise \(A\vee B_0\) would be false under \(\sigma\), could not be tautological, and so would be one of the retained resolvents contradicted by \(\sigma\). Thus all negative clauses and all positive clauses are satisfied. Clauses not mentioning \(v\) were retained and remain true. This proves exact preservation of existential projection for the elimination step.

Eliminate successively every variable of \(G\) outside \(\operatorname{vars}(B)\). The procedure is finite: at each of finitely many steps there are finitely many clauses and finitely many pairs. All clauses in the final working CNF \(G^*\) use only variables of \(B\), and every one is an initial clause or has a finite derivation using only the eliminated variables as pivots. By the established projection equivalence, an assignment to \(\operatorname{vars}(B)\) satisfies \(G^*\) exactly when it extends to a satisfying assignment of \(G\).

Let \(\alpha_B\) assign each variable of \(B\) the value falsifying its unique literal in \(B\). The assignment exists because \(B\) is non-tautological. Since \(G\models B\), it cannot extend to a satisfying assignment of \(G\), and therefore it falsifies some clause \(B'\) of \(G^*\). Every literal of \(B'\) is on a variable of \(B\) and is false under \(\alpha_B\). Its sign must therefore be the sign appearing in \(B\). Thus \(B'\subseteq B\), as required. This also covers \(B=\varnothing\): \(G^*\) then contains the empty clause whenever \(G\) is unsatisfiable. \(\square\)

For the application \(B=C\vee\ell_z\), \(z\in\operatorname{vars}(B)\), so the lemma never pivots on \(z\). Every possible pivot is existential. For an unsatisfiable CNF using only \(E\), apply the lemma with empty \(B\); every pivot is again existential.

## 3. Convert each decision-list test into one legal reduction

Let \(\mathcal L=((\tau_1,c_1),\ldots,(\tau_h,c_h))\) be any covering relative conjunction decision list. Define the early clause

\[
C_i\triangleq\bigvee_{u\in\tau_i}\neg u,
\]

so \(C_i\) is false exactly when \(\tau_i\) is true. Let \(\ell_i\) be \(z\) if \(c_i=0\), and \(\neg z\) if \(c_i=1\); thus \(\ell_i\) is false at \(z=c_i\). We show, in order, that

\[
M\wedge\bigwedge_{j<i}C_j\models C_i\vee\ell_i.
\tag{5}
\]

Suppose a total assignment \((a,b,t)\) satisfied the antecedent and falsified the consequent. Because it satisfies \(D\), \(a\in A\). Because \(C_j(a)=1\) for all \(j<i\), none of the previous tests triggers. Because \(C_i(a)=0\), test \(i\) triggers first, so correctness of the list gives \(f(a)=c_i\). Finally \(\ell_i(b)=0\) gives \(b=c_i=f(a)\). Condition (F) rules out every satisfying late assignment to \(M(a,b,T)\), contradicting the choice of \(t\). This proves (5).

Temporarily allow weakening solely as an auxiliary proof-construction device. Once the earlier \(C_j\) have been obtained, apply §2 to (5), deriving a subclause \(B_i\subseteq C_i\vee\ell_i\) by existential resolutions. If necessary, weaken \(B_i\) to the exact clause \(C_i\vee\ell_i\). Both clauses are non-tautological. Then reduce \(\ell_i\), obtaining \(C_i\). Every retained literal lies in \(E\), so this reduction meets the all-retained-literals condition.

After processing all tests, the CNF

\[
D(E)\wedge C_1\wedge\cdots\wedge C_h
\tag{6}
\]

is propositionally unsatisfiable. A satisfying assignment would lie in \(A\) and falsify every test, contradicting coverage. Formula (6) uses only early existential variables, and each of its clauses is available: the \(D\)-clauses are matrix axioms and each \(C_i\) was derived. Apply §2 with empty target clause to obtain a purely existential resolution refutation. Therefore the temporary proof uses at most \(h\) universal reductions, one per test, and otherwise only initial clauses, existential resolutions, and the stated weakenings. If the empty clause appears earlier, the sequence may stop there.

The use of explicit early clauses \(D\) is material: they permit the final contradiction to be derived without pivoting on \(z\) or paying an extra universal reduction. The theorem does not silently replace this premise with an arbitrary semantic description of a proper domain.

## 4. Remove weakening without increasing reductions

**Lemma.** Every refutation using the ordinary rules fixed above plus non-tautological weakening can be transformed into a refutation using only the ordinary rules, with no increase in the number of resolution lines, universal-reduction lines, or total lines.

**Proof.** Process original lines in order. Maintain, for each original clause \(K\), a reference to an already derived ordinary clause \(K'\subseteq K\). Reusing such a reference is not a new inference or a new proof line.

- If \(K\) is an initial matrix clause, insert that same initial clause and set \(K'=K\).
- If \(K\) is a weakening of its parent \(J\), use the existing representative \(J'\). Since \(J'\subseteq J\subseteq K\), it satisfies the invariant without an added line.
- Suppose \(K=(U\setminus\{p\})\cup(V\setminus\{\neg p\})\) is an ordinary resolvent of \(U,V\) on the existential variable \(p\). If \(p\notin U'\), take \(K'=U'\). The parent \(U\) is non-tautological and contains \(p\), so \(U'\) contains neither sign of \(p\), and \(U'\subseteq U\setminus\{p\}\subseteq K\). If \(\neg p\notin V'\), take \(K'=V'\), with the same subset justification. Otherwise resolve \(U',V'\) on \(p\). Their exact resolvent is a subset of \(K\), hence non-tautological because \(K\) is non-tautological. This adds at most one legal resolution line.
- Suppose \(K=J\setminus\{\ell_z\}\) is a legal universal reduction. If \(\ell_z\notin J'\), use \(K'=J'\subseteq K\), adding no line. If \(\ell_z\in J'\), remove it by one universal reduction. Every retained literal belongs to \(K\), hence precedes \(z\), because the original reduction was legal. The new reduction therefore satisfies the same all-retained-literals condition, and its conclusion is a subset of \(K\).

In each case the representative is available before it is subsequently used, so parent references remain backward. A subset of a non-tautological clause is non-tautological. Every original inference creates at most one new inference of its original non-weakening type. The representative of the final empty clause is itself empty. Stopping there yields the desired refutation and all three count bounds. \(\square\)

Applying this lemma to §3 gives an ordinary Q-resolution refutation with at most \(h\) universal reductions:

\[
\operatorname{UR}(M)\le h.
\tag{7}
\]

One can also avoid auxiliary weakening entirely: retain each derived early subclause as a stronger replacement for \(C_i\). Stronger previous clauses preserve entailment (5); if the next derived subclause contains \(\ell_i\), reduce it, and otherwise retain it unchanged. The final early CNF remains unsatisfiable. The explicit simulation above additionally verifies count preservation for the requested exact-parent construction.

## 5. Existence of minima, equality, and boundaries

A finite covering relative list always exists. For each \(a\in A\), take the full minterm fixing every variable of \(E\) to its value in \(a\), and label it by \(f(a)\). List these minterms in any order. Exactly the minterm for \(a\) triggers on \(a\), so this is a valid list of length \(|A|\). If \(A\) is empty, take the empty list. Thus the nonempty set of achievable list lengths has a least natural number.

Sections 3–4 convert every such list into a finite ordinary refutation, proving that the set of achievable universal-reduction counts is also nonempty and has a least natural number. Taking minima in (4) and (7) proves (C).

If \(A=\varnothing\), then \(D\) is unsatisfiable. Section 2 yields a propositional refutation using only early existential pivots and zero reductions; hence both minima are zero. If \(A\ne\varnothing\), coverage requires at least one test and extraction requires at least one reduction, so both minima are positive. Empty \(E\) or empty \(T\) cause no failure: their assignment spaces contain the unique empty assignment, the elimination proof permits empty variable sets, and a constant-true test is represented by \(C_i=\varnothing\).

No new variable has been introduced at any stage. In particular, when \(E\) contains the outputs of a fixed early circuit \(C\), those outputs and their fixed defining clauses are the only available early features; the construction adds no gates. Every propositional search/derivation used in the existence argument can be chosen finite over the original variables, but its number of clauses may be large.

## What this identifies, and what remains open

The theorem identifies exactly the optimum **number of universal reductions** with the optimum number of covering tests under the stated conventions. It does not bound the full refutation length as a function of that optimum. The existential resolution derivations implementing (5), and the final early propositional refutation, can contain many lines. Their costs must be separately proved before a small list is promoted to a small ordinary proof.

The mathematical converse has no remaining proof obligation within the assumptions stated here. Independent criticism of this reconstruction is still pending. The existing known-literature overlap must remain attached to any use of this result; an exact-count corollary is not evidence of a new general decision-list characterization.
