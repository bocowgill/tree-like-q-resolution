module

public import TreeQRes.DAGDefinitions

@[expose] public section

namespace TreeQRes

inductive CertificateRule (E L : Type) where
  | ax
  | res (left right : ℕ) (pivot : Var E L)
  | ur (parent : ℕ) (sign : Bit)

structure CertificateLine (E L : Type) where
  literals : List (Var E L × Bit)
  rule : CertificateRule E L

namespace CertificateRule

def bounded {E L : Type} (k : ℕ) : CertificateRule E L → Option (DAGStep E L k)
  | .ax => some .ax
  | .res a b v =>
      if ha : a < k then
        if hb : b < k then some (.res ⟨a, ha⟩ ⟨b, hb⟩ v) else none
      else none
  | .ur a b => if ha : a < k then some (.ur ⟨a, ha⟩ b) else none

end CertificateRule

section Check

variable {E L : Type} [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L]

instance (C : Clause E L) : Decidable (Proper C) := by
  unfold Proper
  infer_instance

instance (C : Clause E L) : Decidable (IsEarly C) := by
  unfold IsEarly
  infer_instance

def DAG.checkedLine {n : ℕ} (M : Matrix E L) (G : DAG E L n) (i : Fin n) : Bool :=
  match G.rule i with
  | .ax => decide (G.clause i ∈ M ∧ Proper (G.clause i))
  | .res a b v =>
      decide (v ≠ .z ∧ (v, 1) ∈ G.clause (DAG.parent i a) ∧
        (v, 0) ∈ G.clause (DAG.parent i b) ∧ Proper (G.clause i) ∧
        G.clause i = resolvent (G.clause (DAG.parent i a)) (G.clause (DAG.parent i b)) v)
  | .ur a b =>
      decide (IsEarly (G.clause i) ∧ G.clause (DAG.parent i a) = insert (.z, b) (G.clause i))

theorem DAG.valid_of_checkedLines {n : ℕ} {M : Matrix E L} {G : DAG E L n}
    (h : ∀ i, G.checkedLine M i = true) : G.Valid M := by
  intro i
  have hi := h i
  unfold DAG.checkedLine at hi
  cases e : G.rule i <;> simpa [e, Existential] using hi

/-- The default rule only supplies a total projection to a DAG. The
certificate check separately rejects every failed parent validation. -/
def certificateDAG (lines : Array (CertificateLine E L)) : DAG E L lines.size where
  clause i := lines[i].literals.toFinset
  rule i := (lines[i].rule.bounded i.val).getD .ax

def checkCertificate (M : Matrix E L) (lines : Array (CertificateLine E L)) : Bool :=
  (List.finRange lines.size).all (fun i =>
    (lines[i].rule.bounded i.val).isSome && (certificateDAG lines).checkedLine M i)

theorem valid_of_checkCertificate {M : Matrix E L} {lines : Array (CertificateLine E L)}
    (h : checkCertificate M lines = true) : (certificateDAG lines).Valid M := by
  apply DAG.valid_of_checkedLines
  intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact (Bool.and_eq_true_iff.mp hi).2

end Check
end TreeQRes
