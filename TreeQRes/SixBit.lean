module

public import TreeQRes.SixBitProblem
public import TreeQRes.SixBitData
public import TreeQRes.Exact

@[expose] public noncomputable section

namespace TreeQRes.SixBit

open Finset

private theorem true_union (A B : Matrix (Fin 6) (Fin 5)) (v : Wire → Bit) :
    TrueMatrix (A ∪ B) v ↔ TrueMatrix A v ∧ TrueMatrix B v := by
  simp only [TrueMatrix, mem_union, or_imp, forall_and]

private theorem true_clause_insert (l : Wire × Bit) (C : Clause (Fin 6) (Fin 5))
    (v : Wire → Bit) :
    TrueClause (insert l C) v ↔ (v l.1 = l.2 ∨ TrueClause C v) := by
  simp only [TrueClause,mem_insert,or_and_right,exists_or,exists_eq_left]

private theorem true_clause_singleton (l : Wire × Bit) (v : Wire → Bit) :
    TrueClause {l} v ↔ v l.1 = l.2 := by simp [TrueClause]

private theorem true_matrix_insert (C : Clause (Fin 6) (Fin 5)) (M : Matrix (Fin 6) (Fin 5))
    (v : Wire → Bit) :
    TrueMatrix (insert C M) v ↔ TrueClause C v ∧ TrueMatrix M v := by
  simp only [TrueMatrix,mem_insert,or_imp,forall_and,forall_eq]

private theorem true_matrix_singleton (C : Clause (Fin 6) (Fin 5)) (v : Wire → Bit) :
    TrueMatrix {C} v ↔ TrueClause C v := by simp [TrueMatrix]

private theorem xor_true (a b c : Wire) (v : Wire → Bit) :
    TrueMatrix (xorGate a b c) v ↔ v c = v a + v b := by
  rcases bit_cases (v a) with ha | ha <;>
    rcases bit_cases (v b) with hb | hb <;>
    rcases bit_cases (v c) with hc | hc <;>
    simp only [xorGate,true_matrix_insert,true_matrix_singleton,true_clause_insert,
      true_clause_singleton, ha,hb,hc] <;> decide

private theorem output_true (v : Wire → Bit) :
    TrueMatrix outputClauses v ↔ v .z ≠ v (.late 4) := by
  rcases bit_cases (v .z) with hz | hz <;>
    rcases bit_cases (v (.late 4)) with ht | ht <;>
    simp only [outputClauses,true_matrix_insert,true_matrix_singleton,true_clause_insert,
      true_clause_singleton,hz,ht] <;> decide

private theorem matrix_true (x : Input) (z : Bit) (t : Fin 5 → Bit) :
    TrueMatrix matrix (assignment x z t) ↔
      t 0 = x 0 + x 1 ∧ t 1 = t 0 + x 2 ∧ t 2 = t 1 + x 3 ∧
      t 3 = t 2 + x 4 ∧ t 4 = t 3 + x 5 ∧ z ≠ t 4 := by
  simp only [matrix,true_union,xor_true,output_true,assignment]
  tauto

private theorem early_eq (x : Input) : problem.early x = x := by
  funext i
  simp [Problem.early, problem]

private theorem target_eval (x : Input) : problem.target x = ∑ i, x i := by
  simp [problem,LinearMap.sum_apply]

private theorem response_eval (x : Input) : problem.response x = ∑ i, x i := by
  rw [Problem.response,target_eval]
  simp [problem]

private theorem projection : problem.Projection := by
  intro x z
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨h0,h1,h2,h3,h4,hz⟩ := (matrix_true x z t).mp ht
    refine ⟨x,early_eq x,?_⟩
    rw [response_eval]
    rw [h4,h3,h2,h1,h0] at hz
    simpa [Fin.sum_univ_succ,add_assoc] using hz
  · rintro ⟨y,hy,hz⟩
    rw [early_eq] at hy
    subst y
    rw [response_eval] at hz
    let p0 := x 0 + x 1
    let p1 := p0 + x 2
    let p2 := p1 + x 3
    let p3 := p2 + x 4
    let p4 := p3 + x 5
    refine ⟨![p0,p1,p2,p3,p4],(matrix_true _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
    change z ≠ p4
    simpa [Fin.sum_univ_succ,p0,p1,p2,p3,p4,add_assoc] using hz

private theorem single_sum (i : Fin 6) : (∑ j, (Pi.single i (1:Bit) : Input) j) = 1 := by
  simp [Pi.single_apply]

private theorem target_nonzero : problem.target ≠ 0 := by
  intro h
  have ht := DFunLike.congr_fun h (Pi.single (0 : Fin 6) (1 : Bit))
  rw [target_eval,single_sum] at ht
  exact one_ne_zero ht

private theorem shortest : problem.Shortest univ := by
  refine ⟨rfl,?_⟩
  intro T h
  have he : T = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    have hh := DFunLike.congr_fun h (Pi.single i (1:Bit))
    rw [target_eval,single_sum] at hh
    simp only [LinearMap.sum_apply, problem, LinearMap.proj_apply] at hh
    have hz : (∑ j ∈ T, (Pi.single i (1:Bit) : Input) j) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      simp [hne]
    rw [hz] at hh
    exact zero_ne_one hh
  rw [he]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem proper_matrix : ∀ C ∈ problem.matrix, Proper C := by
  simp only [problem,matrix,xorGate,outputClauses,mem_union,mem_insert,mem_singleton,or_imp,
    forall_and,forall_eq]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem exact_tree : problem.minimum 33 := by
  have h := exact_tree_reductions problem univ shortest target_nonzero proper_matrix projection
  simpa using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked : checkCertificate matrix certificate = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem certificate_size : certificate.size = 294 := by decide +kernel

private def sink : Fin certificate.size := ⟨293, by rw [certificate_size]; decide⟩

set_option maxRecDepth 10000 in
private theorem sink_empty : (certificateDAG certificate).clause sink = ∅ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem reduction_count : (certificateDAG certificate).reductions = 25 := by
  decide +kernel

/-- On the original six-bit QParity matrix the tree minimum is exactly 33
universal reductions, and an explicit ordinary DAG refutation uses 25. -/
theorem six_bit_sharing :
    problem.minimum 33 ∧
      ∃ (n : ℕ) (G : DAG (Fin 6) (Fin 5) n) (i : Fin n),
        G.Valid problem.matrix ∧ G.clause i = ∅ ∧ G.reductions = 25 :=
  ⟨exact_tree, certificate.size, certificateDAG certificate, sink,
    valid_of_checkCertificate checked, sink_empty, reduction_count⟩

end TreeQRes.SixBit
