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
end TreeQRes

@[expose] public section

namespace TreeQRes

/-- A line's parents have indices strictly smaller than that line. -/
inductive DAGStep (E L : Type) (i : ℕ) where
  | ax
  | res (left right : Fin i) (pivot : Var E L)
  | ur (parent : Fin i) (sign : Bit)

/-- A finite proof graph with explicit, ordered line identities. Reusing a
line in several inferences does not create another occurrence of that line. -/
structure DAG (E L : Type) (n : ℕ) where
  clause : Fin n → Clause E L
  rule : (i : Fin n) → DAGStep E L i.val

namespace DAG

variable {E L : Type} {n : ℕ}

def parent (i : Fin n) (p : Fin i.val) : Fin n :=
  ⟨p.val, p.isLt.trans i.isLt⟩

@[simp] theorem parent_lt (i : Fin n) (p : Fin i.val) : (parent i p).val < i.val :=
  p.isLt

/-- Each line obeys the same ordinary rule as the corresponding constructor
of the original proof tree. The conclusion of a resolution is its exact
resolvent. The only universal variable is z. -/
def Valid [DecidableEq E] [DecidableEq L] (M : Matrix E L) (G : DAG E L n) : Prop :=
  ∀ i, match G.rule i with
  | .ax => G.clause i ∈ M ∧ Proper (G.clause i)
  | .res a b v =>
      Existential v ∧ (v, 1) ∈ G.clause (parent i a) ∧
      (v, 0) ∈ G.clause (parent i b) ∧ Proper (G.clause i) ∧
      G.clause i = resolvent (G.clause (parent i a)) (G.clause (parent i b)) v
  | .ur a b =>
      IsEarly (G.clause i) ∧ G.clause (parent i a) = insert (.z, b) (G.clause i)

def isReduction (G : DAG E L n) (i : Fin n) : Bool :=
  match G.rule i with
  | .ur .. => true
  | _ => false

/-- The first reduction lines encountered on backward dependency paths.
The current line itself is included when it is a reduction. Set union
identifies repeated routes containing only propositional steps. -/
def frontier (G : DAG E L n) (i : Fin n) : Finset (Fin n) :=
  match G.rule i with
  | .ax => ∅
  | .res a b _ => G.frontier (parent i a) ∪ G.frontier (parent i b)
  | .ur .. => {i}
termination_by i.val
decreasing_by all_goals exact parent_lt _ _

def children (G : DAG E L n) (i : Fin n) : Finset (Fin n) :=
  match G.rule i with
  | .ur a _ => G.frontier (parent i a)
  | _ => ∅

/-- Every nonempty reduction sequence starting at i, with length bounded
by fuel. Singleton sequences are included, whether or not they extend. -/
def historiesFrom (G : DAG E L n) : ℕ → Fin n → Finset (List (Fin n))
  | 0, _ => ∅
  | fuel + 1, i =>
      insert [i] ((G.children i).biUnion fun j =>
        (G.historiesFrom fuel j).map ⟨List.cons i, List.cons_injective⟩)

/-- Backward sequences of reduction line identities from the sink. Fuel
n is sufficient since each step moves to a strictly smaller line.
Propositional steps never occur in the sequence. -/
def reductionSequences (G : DAG E L n) (sink : Fin n) : Finset (List (Fin n)) :=
  (G.frontier sink).biUnion (G.historiesFrom n)

def reductions (G : DAG E L n) : ℕ :=
  (Finset.univ.filter fun i => G.isReduction i = true).card

end DAG
end TreeQRes

@[expose] public noncomputable section

namespace TreeQRes.SixBit

abbrev Input := Fin 6 → Bit
abbrev Wire := Var (Fin 6) (Fin 5)

def xorGate (a b c : Wire) : Matrix (Fin 6) (Fin 5) :=
  {{(a,1),(b,1),(c,0)}, {(a,1),(b,0),(c,1)},
   {(a,0),(b,1),(c,1)}, {(a,0),(b,0),(c,0)}}

def outputClauses : Matrix (Fin 6) (Fin 5) :=
  {{(.z,1),(.late 4,1)}, {(.z,0),(.late 4,0)}}

/-- Six original input bits, one universal choice z, and the original
five late XOR gates. Both proof models use these same 22 clauses. -/
def matrix : Matrix (Fin 6) (Fin 5) :=
  xorGate (.early 0) (.early 1) (.late 0) ∪
  xorGate (.late 0) (.early 2) (.late 1) ∪
  xorGate (.late 1) (.early 3) (.late 2) ∪
  xorGate (.late 2) (.early 4) (.late 3) ∪
  xorGate (.late 3) (.early 5) (.late 4) ∪ outputClauses

def problem : Problem (Fin 6) (Fin 5) Input where
  rows := fun i => LinearMap.proj i
  offsets := fun _ => 0
  target := ∑ i : Fin 6, LinearMap.proj i
  offset := 0
  matrix := matrix

end TreeQRes.SixBit

namespace TreeQRes

theorem exact_tree_reductions {E L V : Type}
    [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L]
    [AddCommGroup V] [Module Bit V] [Fintype V]
    (P : Problem E L V) (S : Finset E) (short : P.Shortest S)
    (nonzero : P.target ≠ 0) (wellFormed : ∀ C ∈ P.matrix, Proper C)
    (projection : P.Projection) : P.minimum (2 ^ (S.card - 1) + 1) := by
  sorry

end TreeQRes

namespace TreeQRes

theorem dag_reduction_sequence_bound {E L V : Type} {n : ℕ}
    [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L]
    [AddCommGroup V] [Module Bit V] [Fintype V]
    (P : Problem E L V) (S : Finset E) (short : P.Shortest S)
    (nonzero : P.target ≠ 0) (projection : P.Projection)
    (G : DAG E L n) (wf : G.Valid P.matrix) (sink : Fin n) (empty : G.clause sink = ∅) :
    2 ^ (S.card - 1) + 1 ≤ (G.reductionSequences sink).card := by
  sorry

end TreeQRes

namespace TreeQRes.SixBit

theorem six_bit_sharing :
    problem.minimum 33 ∧
      ∃ (n : ℕ) (G : DAG (Fin 6) (Fin 5) n) (i : Fin n),
        G.Valid problem.matrix ∧ G.clause i = ∅ ∧ G.reductions = 25 := by
  sorry

end TreeQRes.SixBit
