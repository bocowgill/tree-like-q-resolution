# Counting reduction sequences in proofs with sharing

Fix an ordinary Q-resolution problem with one universal variable, a finite binary input space, and the same affine satisfying projection as in the exact tree theorem. Let $\rho$ be the minimum number of available early coordinate forms whose linear parts sum to the nonzero target normal.

## The count

From a proof line, follow all dependencies backwards until reaching either an axiom or the first universal-reduction line. Keep only the set of reached reduction identities. Starting with the cut at the empty clause, iterate this operation at the premise of each reached reduction. A history is any nonempty sequence of reduction identities obtained this way, including every prefix. A reduction at the sink is itself the first reached line. Distinct propositional routes to the same next reduction contribute one child. Distinct histories reaching a shared reduction contribute separately. Lines unreachable from the sink contribute zero.

If $m_i$ counts the histories ending at reduction $i$, the theorem gives

$$
\sum_i m_i \ge 2^{\rho-1}+1 .
$$

[DAGDefinitions.lean](TreeQRes/DAGDefinitions.lean) fixes the line rules and the history set. [DAGCuts.lean](TreeQRes/DAGCuts.lean) proves propositional truth propagation at each cut and the required covering properties. [DAGCounting.lean](TreeQRes/DAGCounting.lean) identifies the histories with all chains of consecutive first cuts. Strictly backward parent references bound the length, so the finite recursion budget includes every chain. The proof unfolds these histories into a forest and applies finite affine-slice cardinality bounds. At a mixed slice the two target bits have equal cardinality. The first cut covers the full cube. Each internal cut covers the half on which its reduction's provisional response is wrong. The extra node in the lower bound comes either from an internal reduction or from the stronger full-cube count when the first cut is already monochromatic.

## The six-bit comparison

Both proof models use the same original 22-clause QParity matrix. The six early inputs are independent coordinates, and the five late gates compute successive XORs. The final two clauses require the universal bit and the final XOR to disagree. Lean verifies that the exact satisfying projection holds and that all six input coordinates are needed to express the target. The existing tree theorem gives the minimum of 33 universal reductions.

For each three-bit block, take four even-parity patterns with answer zero and a true default with answer one. Take the 25 ordered pairs of tests from these two lists and XOR their answers. For each pair the trace generator derives a subclause of the corresponding guarded clause by existential resolution from the original matrix and available earlier reductions, then reduces the universal literal. Clauses are stored with explicit backward references. The resulting 294-line trace contains 25 universal reductions and ends in the empty clause. The generator uses temporary assignments to guide resolution. Only actual matrix axioms, exact resolvents and ordinary universal reductions appear in its output.

[SixBitProblem.lean](TreeQRes/SixBitProblem.lean) defines the matrix, [SixBitData.lean](TreeQRes/SixBitData.lean) contains the generated trace, and [SixBit.lean](TreeQRes/SixBit.lean) proves the comparison. Lean's kernel checks every trace rule and the exact reduction count through [DAGCheck.lean](TreeQRes/DAGCheck.lean). The 25 is an attained DAG count. Exact optimality for the DAG is a separate question. The comparison counts universal reductions on a fixed matrix.

This extends the existing W005 package and informs prospective PR10/PR11 work. There is no direct dependency on the frozen chess theorem.
