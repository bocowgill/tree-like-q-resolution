module

public import TreeQRes.Lower
public import TreeQRes.Upper

@[expose] public section

namespace TreeQRes

/-- The shortest available affine word determines the exact minimum
number of universal-reduction occurrences in tree-like ordinary
Q-resolution, for each fixed matrix with the stated projection. -/
theorem exact_tree_reductions {E L V : Type}
    [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L]
    [AddCommGroup V] [Module Bit V] [Fintype V]
    (P : Problem E L V) (S : Finset E) (short : P.Shortest S)
    (nonzero : P.target ≠ 0) (wellFormed : ∀ C ∈ P.matrix, Proper C)
    (projection : P.Projection) : P.minimum (2 ^ (S.card - 1) + 1) := by
  exact ⟨P.upper short nonzero wellFormed projection,
    fun _ refutation => P.lower short nonzero projection refutation⟩

end TreeQRes
