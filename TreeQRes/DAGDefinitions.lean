module

public import TreeQRes.Definitions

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
