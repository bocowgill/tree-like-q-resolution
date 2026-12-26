# Exact reduction count when dependencies cannot be reused

**Status.** Paper proof developed after the independent review freeze.
Self-checked only. It is separate from (S), (B), (L) and their review.

Fix the single-universal functional projection in [transfer.md](transfer.md).
The early assignment \(e(x)\) consists of the original independent
bits and the actual affine outputs of a fixed circuit, with explicit
early defining clauses. The available dictionary contains all those
coordinates, including internal ones. Write \(p(x)\) for the required
nonconstant affine response and \(\rho\) for the word length of its
linear part. For consistent early assignments the matrix admits a late
completion exactly when \(z\ne p(x)\). The ordinary rules are the ones
in that note. The late part may be arbitrary subject to this condition.
Tree-like proofs can repeat matrix axioms, but each derived occurrence
feeds at most one inference. A reused derivation has to be copied
and paid again.

**Theorem.** In every such fixed matrix the minimum number of
universal reductions in a tree-like ordinary Q-resolution refutation
is exactly
\[
                          2^{\rho-1}+1 .                          \tag{T}
\]
In fact the same minimum holds under the weaker restriction that
each reduction node has only one distinct sequence of reduction
nodes on backward paths to it from the sink. Forget the purely
propositional nodes in such a sequence. Trim unused proof nodes.
If \(m_i\) is the number of distinct such sequences to reduction
\(i\) in a general proof DAG, then
\[
          \boxed{\qquad \sum_i m_i\ \ge\ 2^{\rho-1}+1 .\qquad}  \tag{T1}
\]
In particular \(R\max_i m_i\ge2^{\rho-1}+1\) for \(R\) reductions.
This is an explicit price for reusing intermediate conclusions.
The number of sequences can be exponentially larger than \(R\).

For QParity with the stated charged late extensions, see the
[tree-like total-size construction](tree-cost.md). For a fixed matrix
the upper bound in this note alone counts only reductions. No
propositional cost estimate for arbitrary matrices is implicit.

## 1. Stop at the next reduction

Orient dependencies from the empty clause backwards to axioms.
Adjoin a dummy start with the empty-clause line as its sole premise,
so the case of a final reduction is included. From the start, or
from a reduction, follow each backwards path of positive length,
stopping at the **first** other reduction, or at an axiom if none.
Call the reached reductions the children. Keep distinct children,
without counting which resolution-only segment was used. This
defines a finite acyclic graph on the start and reductions.

At reduction \(i\), write the parent and conclusion
\(C_i\vee \ell_i(z)\to C_i\), let \(b_i\) falsify \(\ell_i\), and
let \(T_i\) be the original inputs on which \(C_i(e(x))\) is false.
These are affine subspaces or empty sets. Two local assertions suffice.

1. The tests at children of the start cover all inputs.
2. For \(x\in T_i\) with \(p(x)\ne b_i\), some child \(j\) of \(i\)
   has \(x\in T_j\).

For the first, take a satisfying extension at \(z=1-p(x)\).
If all the reached conclusions hold, propositional soundness up to
the cut would make the empty clause true. For the second, take
\(z=b_i\) and a satisfying extension, which exists exactly on
the specified wrong side. The same reasoning up to the child cut
would make the parent of \(i\) true, though both of its disjuncts
are false. This uses only ordinary propositional resolution between
successive cuts. No child is presumed to answer correctly by itself.

## 2. A mass bound with only one factor of two

Unfold just this graph into its distinct sequences from the start.
Its number of non-start nodes is \(\sum_i m_i\). A node stores the
nonempty affine intersection \(H\) of tests on its path, starting
at the whole cube. Ignore impossible paths. Stop a path as soon as
\(p\) is constant on \(H\). On every other intersection the two
target bits are exactly equiprobable. Write \(\mu(H)=|H|/2^n\).

Send probability one from the start. At the start draw a uniform
point and select a child whose test contains it, breaking ties by
a fixed order. At an internal reduction \(i\) draw a **new**
uniform point of \(H\cap\{p\ne b_i\}\). Choose a child containing
the point. Both choices are always possible by §1. The sampled point
is not carried forward. Only the intersection of the actual tests
is retained, without the temporary target condition.

For a child with intersection \(H'=H\cap T_j\), the start transition
has probability at most \(\mu(H')/\mu(H)\). At a reduction the bound
is
\[
 \Pr[j\mid\text{path}]
   \ \le\ \frac{\mu(H'\cap\{p\ne b_i\})}{\mu(H)/2}
   \ \le\
   \begin{cases}
      \mu(H')/\mu(H),&p\text{ nonconstant on }H',\\
      2\mu(H')/\mu(H),&p\text{ constant on }H'.
   \end{cases}
\]
Thus the possible factor of two occurs **only at the last step**.
The process terminates by acyclicity and the guaranteed existence
of a child at every nonterminal state. Each terminal path has
probability at most \(2\mu(H)\). On its final slice the target
normal lies in the joint span of the actual test rows. A basis
comes from actual rows, so its codimension is at least \(\rho\).
Each terminal path therefore has probability at most \(2^{1-\rho}\).

There are at least \(2^{\rho-1}\) terminal sequences of positive
probability. If any visited reduction is nonterminal it adds at
least one further node to the unfolding. Otherwise every path stops
at the first reduction, where the factor of two was unnecessary.
There are then at least \(2^\rho\ge2^{\rho-1}+1\) terminal sequences.
This proves (T1), including \(\rho=1\). In a proof tree there is
only one route to each derived occurrence, hence \(m_i=1\).

## 3. Attaining the count on the fixed matrix

Take \(\rho\) actual early labels giving a shortest word. Their
linear parts are independent since a dependent subcollection can
be deleted without changing the sum. Their values \(b=(b_1,\ldots,
b_\rho)\) thus attain every string. On that cube write
\(p(x)=\bigoplus_j b_j(x)+\delta\), now using \(b_j\) as actual
coordinate names, not the reduction signs of §1. Let \(D_a\)
be the early clause excluding \(b=a\) and \(c(a)\) the indicated
parity with offset. Write \(\ell_0=z,\ \ell_1=\neg z\).

The matrix propositionally implies \(D_a\vee\ell_{c(a)}\) for every
\(a\). Inconsistent early assignments violate an explicit defining
clause. Otherwise falsifying the target clause would put \(z=p(x)\).
By [the protected elimination lemma](../proofs/reduction-count-characterization.md)
§2, existential pivots alone derive a subclause, since \(z\) is
protected. In fact the subclause must be exact. To see necessity
of the \(z\)-literal, take the pattern \(a\) and its satisfying
completion with \(z=1-c(a)\). To see necessity of any one early
literal, flip that coordinate alone in \(a\) and take its satisfying
completion, now with \(z=c(a)\). Exactly the literal under test is
true in either witness. Unfold each of these finite propositional
proofs separately into a tree. This costs no universal reductions.

For the \(2^{\rho-1}\) patterns with \(c(a)=0\), reduce \(z\) from
the derived clause, obtaining \(D_a\). For the other patterns keep
\(D_a\vee\neg z\). At each pair differing on the last coordinate,
resolve on that coordinate, obtaining the clause excluding their
common prefix together with \(\neg z\), since exactly one partner
had that literal. Continue in the binary tree on earlier coordinates.
All subsequent pairs have the same \(z\)-literal. There is no
tautology, every pivot is existential, and each subtree is used
once. The result is the unit \(\neg z\), reduced once to empty.
This proves (T), and also attains (T1) with just one sequence to
each reduction. The last reduction depends on earlier reductions.
An ancestor-separated proof would have a different restriction.

## 4. Consequences for reuse, ordering and the original question

In an arbitrary DAG, the ordered list of reduction nodes on a path
is determined by its subset, because all paths respect a fixed
topological order. If a path contains at most \(d\) reductions, then
\[
          2^{\rho-1}+1
           \ \le\ \sum_i m_i
           \ \le\ \sum_{j=1}^d\binom Rj
           \ \le\ (eR/d)^d
             \qquad(1\le d\le R).
\]
The last bound follows by expanding \((1+d/R)^R\). Thus the
exponent is linear in \(\rho\) for bounded reduction depth.
If \(\max_i m_i\le R^c\), the stronger bound (T1) gives
\(\log_2 R\ge(\rho-1)/(1+c)\).

The same local reasoning gives a list version. Normalize the final
rule to true, take it as the sole child of the start, and at every
rule take all strictly earlier rules with the **opposite** answer
as children. On its wrong side, the real first winner supplies one
such child. The proof of §2 applies. In particular the number of
strictly decreasing alternating chains starting at the default and
ending at the **first** constant joint intersection is at least
\(2^{\rho-1}\), even if only chains realized in the tie-broken walk
are counted. These are chains of jointly consistent tests. If
\(a\) is the number of changes of label along the normalized list,
then
\[
               2^{\rho-1}\le\sum_{j=1}^{a}\binom{L-1}j
                        \le(e(L-1)/a)^a .
\]
The default itself cannot be terminal. A nonconstant target requires
\(a\ge1\). Empty or redundant tests need not be retained in a list
prior to applying this statement.

These are exponential lower bounds on **paths**, with corresponding
bounds on actual nodes when reuse is limited. They do not prove
a bound of \(2^{\Omega(\rho)}\) on the number of distinct entries
of an unrestricted list. In particular a complete precedence graph
can have exponentially many paths in its number of nodes. The
first missing step for this route would control the number of
different histories leading to each rule, or narrow the allowed
child sets while preserving both coverage assertions. A cardinality
bound on histories needs an argument beyond the mass calculation.
