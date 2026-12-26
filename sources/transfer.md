# From exact lists to charged ordinary Q-resolution

The dependency is W005 theory for prospective PR10/PR11. There is no
direct chess-root edge. These are paper consequences, with an
independent lower-bound argument and separate upper-bound accounting.

## Fixed policy

There are \(n\ge2\) input variables, all \(k\) outputs of a fixed
acyclic binary affine circuit, one universal bit \(z\), then existential
variables for the usual prefix XORs \(t_2,\ldots,t_n\) and permitted
static late helpers. The inputs and all early gates are existential
before \(z\). Keep every defining clause, in the simplification
convention of [the fixed-circuit note](../proofs/fixed-summary-full-size.md)
§2. Keep \(z\vee t_n\) and \(\neg z\vee\neg t_n\). The late helpers
used for the upper bound are charged acyclic XOR definitions. For the
lower bound it suffices that on every consistent early assignment the
late matrix is satisfiable exactly when \(z\) differs from the input
parity. Early consistency clauses must be explicit. In particular
the full early coordinate dictionary includes *internal* gate outputs.

Count each non-tautological exact existential resolution and each
ordinary universal reduction. Count all initial clauses, including
definitions, in charged lines. With the single universal variable,
deleting it must leave only early literals. Use no universal pivots,
long-distance merges or dynamically inserted early extensions.

## Why the lower bound applies

For each universal reduction in order, write its parent as
\(C_i\vee\ell_i(z)\) and its conclusion as \(C_i\). Test the conjunction
falsifying \(C_i\), returning the bit falsifying \(\ell_i\). All of
these are literals of available early coordinates. An empty conclusion
gives a counted true test.

Fix any original input and its unique consistent early extension.
If the first firing test returns a wrong bit, set \(z\) to that bit.
There is a late satisfying assignment. It satisfies the earlier
reduction conclusions since the corresponding tests did not fire.
Induction through the proof up to the current parent now preserves
truth, by propositional resolution and those earlier conclusions.
But this parent is false. If no test fires, use the wrong bit
and the same argument through the empty clause. Thus coverage and
first-match correctness hold, without adding a default. In particular
\[
       D(A,p)\le R \le \text{charged lines}.
\]
This direction is independent of the cost of deriving any list.
For a fixed matrix [the reduction-count note](../proofs/reduction-count-characterization.md)
§§2–5 gives the reverse inequality for the *minimum number of reductions*
by finite propositional elimination and removal of weakening. That
construction need not have polynomial total size.

## What gives an upper bound

[The interleaved construction](../proofs/interleaved-block-upper.md)
§11 chooses a smallest representation of size \(\rho\), with its
offset, from the existing early dictionary. It makes blocks of at
most three, computes their parities and their total with charged
**late** gates, and derives equality with the original chain using
the cited late normalization. With \(q=n+k\) and
\(P(r)=5^{\lfloor r/3\rfloor}(1,2,3)_{r\bmod 3}\) (index from zero),
the displayed bounds there are
\[
 R\le P(\rho),\quad
 \text{lines}\le78{,}755\,q^2+256P(\rho),\quad
 \text{literals}=O(q^2+\rho P(\rho)),\quad
 \text{bits}=O(q^3+q^2P(\rho)).
\]
This uses \(k+n+\rho-2+\mathbf1_{\{\rho\bmod3=1\}}\) gates before
normalization, including all \(k\) and the copy in the one-bit
remainder case. Normalization gates, defining clauses, guarded
inferences and their references are charged in those bounds. The
upper bound is an application of the earlier paper construction,
not a general efficient compiler for short lists. A weaker sufficient
upper bound also follows from its separated construction by enumerating
the \(\rho\) selected bits and using the charged normalization once.

## Transfer at every scale, including bounded fractional packing

For a useful generalization of (3), restrict the original input to any
affine subspace of dimension \(d\). If the induced target is nonconstant
and has actual restricted distance \(h\), the list still works there
with no increased length, so
\[
             \log_2 R\ge\frac{h}{4e}2^{-2d/h}.
\]
The restricted dictionary still spans because the inputs are present.
The distance must be proved after restriction. Consequently whenever
\(d=O(\rho)\) and \(h=\Omega(\rho)\), the upper and lower rates
agree up to constants in the exponent, with additive polynomial
overhead for total lines.

Here is a two-parameter application. For \(n\ge d\) and sufficiently
large even \(d\), partition the inputs into \(d\) nonempty groups.
Compute each group parity by its own prefix chain, using \(n-d\)
gates (use the input itself for a singleton). On the \(d\) results
put [the charged bounded-packing family](charged-family.md) with
dimension \(d\), adding \(264d+d/2\) gates. These are all the early
gates. Now
\[
 \rho\le d,\qquad \rho\ge h>d/128,\qquad \tau^*\le64.
\]
Indeed keep one input per group free and set the others to zero.
The inputs and every group-chain intermediate restrict to zero or
one retained input. The remaining circuit is exactly the \(d\)-input
example. Adding zero and duplicate labels cannot shorten its minimum,
and any global expression restricts to an expression. For packing,
any full-target-odd direction induces a nonzero vector of group
parities, so the same final \(256d\) capacity inequalities apply on
the *original* input space.

Thus for this nonuniform family with \(k=O(n)\), \(\log_2 D=\Theta(d)\)
and the charged ordinary proof size is bounded below by \(2^{\Omega(d)}\)
and above by \(O(n^2+5^{d/3})\). Along any such sequence, polynomial
charged proofs exist **if and only if** \(d=O(\log n)\), equivalently
\(\rho=O(\log n)\). The implication for necessity uses the line lower
bound, and sufficiency uses the separate upper construction. It also
holds for explicit bit size by the displayed bit upper bound and the
cost of recording each inference. The conclusion holds with constant
fractional packing on both sides of the transition.

For arbitrary polynomial-size circuits the sufficient direction is
unchanged. The [sharpened multiscale bound](log-square.md) imposes the necessary
condition
\[
     \rho\le 2^{O(\sqrt{\log n})}=n^{o(1)}
\]
for polynomial-size charged refutations. Indeed such refutations
give \(\ell=O(\log n)\) in (S). In particular, \(\rho=n^{\Omega(1)}\)
forces at least \(n^{\Omega(\log n)}\) reductions.
These are asymptotic statements for \(n\) growing. Independently,
with \(d=n\), (3) implies the weaker necessary condition
\(\rho=O(n/\log n)\) for polynomial charged proofs as \(n\) grows.
Indeed if \(\rho\ge4n/\log_2 n\), the bound is at least
\(\sqrt n/(e\log_2 n)\) on the log of the length, eventually larger
than any fixed multiple of \(\log n\). The much stronger necessary
condition \(\rho=O(\log n)\) remains the intended general target.
Neither the arbitrary-label approximation theorem nor its random-label
lower bound is an exact-list lower bound for the QParity target.

No efficient search for optimal summaries or certificates, standard
machine checker bound, independent strategy-program lower bound,
general proof-system separation or theorem about chess follows.
