module

public import Mathlib

@[expose] public section

/-! A fixed PCNF with prefix ∃ early, ∀ z, ∃ late. Clauses are sets of
signed literals. Each constructor of Proof contributes an occurrence. -/

namespace TreeQRes

open scoped BigOperators

abbrev Bit := ZMod 2

inductive Var (E L : Type) where
  | early (i : E)
  | z
  | late (j : L)
  deriving DecidableEq, Fintype

abbrev Clause (E L : Type) := Finset (Var E L × Bit)
abbrev Matrix (E L : Type) := Finset (Clause E L)

def assignment {E L : Type} (early : E → Bit) (z : Bit) (late : L → Bit) :
    Var E L → Bit
  | .early i => early i
  | .z => z
  | .late j => late j

def TrueClause {E L : Type} (C : Clause E L) (v : Var E L → Bit) : Prop :=
  ∃ l ∈ C, v l.1 = l.2

def TrueMatrix {E L : Type} (M : Matrix E L) (v : Var E L → Bit) : Prop :=
  ∀ C ∈ M, TrueClause C v

def Proper {E L : Type} (C : Clause E L) : Prop :=
  ∀ v, ¬ ((v, 0) ∈ C ∧ (v, 1) ∈ C)

def IsEarly {E L : Type} (C : Clause E L) : Prop :=
  ∀ l ∈ C, ∃ i : E, l.1 = .early i

def Existential {E L : Type} (v : Var E L) : Prop := v ≠ .z

section Rules
variable {E L : Type} [DecidableEq E] [DecidableEq L]

def resolvent (C D : Clause E L) (v : Var E L) : Clause E L :=
  C.erase (v, 1) ∪ D.erase (v, 0)

/-- Exact resolution and ordinary universal reduction, with no weakening.
The index counts just universal reductions. Two uses of a premise are two
separate subtrees even if they have equal clauses or equal proofs. -/
inductive Proof (M : Matrix E L) : Clause E L → ℕ → Prop
  | ax {C} : C ∈ M → Proper C → Proof M C 0
  | res {C D v i j} : Existential v → (v, 1) ∈ C → (v, 0) ∈ D →
      Proper (resolvent C D v) →
      Proof M C i → Proof M D j → Proof M (resolvent C D v) (i + j)
  | ur {C b i} : IsEarly C → Proof M (insert (.z, b) C) i → Proof M C (i + 1)

end Rules

structure Problem (E L V : Type) [AddCommGroup V] [Module Bit V] where
  rows : E → V →ₗ[Bit] Bit
  offsets : E → Bit
  target : V →ₗ[Bit] Bit
  offset : Bit
  matrix : Matrix E L

namespace Problem

variable {E L V : Type} [AddCommGroup V] [Module Bit V]

def early (P : Problem E L V) (x : V) (i : E) : Bit := P.rows i x + P.offsets i
def response (P : Problem E L V) (x : V) : Bit := P.target x + P.offset

/-- Exact satisfying projection on the fixed early and universal variables.
The witness x realizes the full early assignment, including internal early
gate outputs whenever those are present. -/
def Projection (P : Problem E L V) : Prop :=
  ∀ (a : E → Bit) (z : Bit),
    (∃ late : L → Bit, TrueMatrix P.matrix (assignment a z late)) ↔
      ∃ x : V, P.early x = a ∧ z ≠ P.response x

/-- The original available early coordinates are the only letters. In
characteristic two any sum reduces to a sum of distinct coordinates. -/
def Shortest (P : Problem E L V) (S : Finset E) : Prop :=
  (∑ i ∈ S, P.rows i) = P.target ∧
  ∀ T : Finset E, (∑ i ∈ T, P.rows i) = P.target → S.card ≤ T.card

def minimum (P : Problem E L V) [DecidableEq E] [DecidableEq L] (r : ℕ) : Prop :=
  Proof P.matrix ∅ r ∧ ∀ k, Proof P.matrix ∅ k → r ≤ k

end Problem

/-- The shortest available affine word determines the exact minimum
number of universal-reduction occurrences in tree-like ordinary
Q-resolution, for each fixed matrix with the stated projection. -/
theorem exact_tree_reductions {E L V : Type}
    [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L]
    [AddCommGroup V] [Module Bit V] [Fintype V]
    (P : Problem E L V) (S : Finset E) (short : P.Shortest S)
    (nonzero : P.target ≠ 0) (wellFormed : ∀ C ∈ P.matrix, Proper C)
    (projection : P.Projection) : P.minimum (2 ^ (S.card - 1) + 1) := by
  sorry

end TreeQRes
