# Exact universal-reduction count

Fix a finite vector space $V$ over the field of two elements, finite
sets of early and late variables $E$ and $L$, and a single universal
variable $z$. The prefix is $exists E,orall z,exists L$.
The matrix $M$ is a finite set of nontautological clauses. For each
$iin E$ the available affine feature is $e_i(x)=a_i(x)+c_i$, with
$a_i$ linear. The target is $p(x)=q(x)+c$ with $q
e 0$.

The satisfying projection is exact. For each early assignment $a$ and
bit $b$, there is a late assignment satisfying $M(a,b,cdot)$ if and only
if there is an $xin V$ with $e(x)=a$ and $b
e p(x)$. For a circuit
encoding, all input and internal early variables are coordinates of
$e$. Its explicit early defining clauses exclude inconsistent early
assignments. The projection in Lean states the entire requirement
directly and allows other fixed matrices with the same property.

A word is a set of coordinate indices whose linear forms sum to $q$.
A shortest word $S$ is assumed to exist and $ho=|S|$. The rules
are matrix axioms, exact existential resolution with a nontautological
resolvent, and deletion of the $z$-literal when all retained literals
are early. The inductive derivation represents occurrences. The cost
of resolution adds both premise counts. The cost of reduction adds
one. Equal premise subtrees still contribute both counts.

## Lower bound

Cut the proof at its first universal-reduction occurrences when
traversing toward the axioms. Between cuts, propositional soundness
propagates truth from the axioms and the reached reduction
conclusions. Let the test at a reduction be the affine slice on which
its conclusion is false. Let its answer be the bit falsifying its
deleted literal. All top tests cover $V$. Indeed, an input outside
them would have a satisfying extension at the wrong target bit, and
truth would propagate to the empty clause. At any reduction, its
children cover the part of its test on which its answer disagrees
with the target, by applying the same argument to the premise at that
answer bit. This is formalized by the [cut forest](TreeQRes/Lower.lean).

An intersection of tests is affine or empty. If the target is
constant there, then its normal is in the span of the actual queried
normals. An independent basis among those normals has at least
$ho$ elements, because the target can be written as a sum of basis
elements. Let $d=dim V$ and set $B=2^{d-ho}$. Such a slice has
at most $B$ points. If the target varies on the slice, translation
by a direction changing its value swaps the two equal-sized color
classes. Both facts are [proved in Lean](TreeQRes/SliceCard.lean).

For a forest restricted to any intersection of earlier tests, on
either color the total number of points covered by top tests is at
most $B$ times the number of reduction occurrences. Join two forests
by subadditivity of cardinality. At a reduction with a constant
intersection, pay at most $B$. At a reduction with a mixed
intersection, use equality of the two color counts and cover its
wrong-answer color with the children. This pays at most $B$ times
the children's count, saving the current occurrence. Positivity of
$B$ makes the bound strict if any top intersection is mixed.
At the root, if a top test is mixed, coverage of half the cube gives
$2^{d-1}<B R$. Otherwise use both colors and get $2^dle B R$.
Either inequality gives $Rge 2^{ho-1}+1$, including $ho=1$.

## Upper bound

Minimality makes the word's normals independent. Consequently all
assignments to its selected features occur. For each pattern $a$,
let $D_a$ be its blocking clause and $b$ the target bit determined
by that pattern. The matrix entails $D_alor(z
e b)$. The
[propositional subclause lemma](TreeQRes/Propositional.lean) derives a
subclause while protecting all target-clause variables from pivoting.
It splits the free variables and keeps a falsified matrix clause at
a leaf. Recursing back, it retains a pivot-free branch if possible
and otherwise resolves the two branches.

The subclause is exact. For the universal literal, take the pattern
$a$ and the satisfying extension at $z=1-b$. For an early literal,
flip its coordinate alone and take the satisfying extension at $z=b$.
In each case exactly the requested literal is true in the target
clause, so propositional soundness forces it into the subclause.

Fix one selected coordinate and pair the patterns that differ only
there. Each pair has one target-zero and one target-one pattern.
Reduce the positive $z$-literal in the former clause. Resolve the
pair on the fixed coordinate, retaining the negative $z$-literal
from the other clause. This uses one universal reduction for each
of $2^{ho-1}$ pairs. Resolve the remaining early coordinates in a
binary tree, then reduce the final unit $
eg z$. The construction
[uses exactly the claimed count](TreeQRes/Upper.lean).

The historical proof also gives a paper-level bound for a proof DAG
weighted by different reduction histories. The present Lean theorem
concerns the tree occurrence count. Its project dependency is
prospective PR10/PR11, independently of the chess conjecture.
