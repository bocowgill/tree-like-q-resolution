module

public import TreeQRes.DAGDefinitions
public import TreeQRes.Lower

@[expose] public section

namespace TreeQRes
namespace DAG

open Finset

variable {E L : Type} {n : ℕ}

theorem frontier_mem (G : DAG E L n) (i j : Fin n) (hj : j ∈ G.frontier i) :
    G.isReduction j = true ∧ j.val ≤ i.val := by
  rw [frontier] at hj
  cases h : G.rule i with
  | ax => simp [h] at hj
  | res a b v =>
    rw [h, mem_union] at hj
    rcases hj with ha | hb
    · obtain ⟨hr,hl⟩ := G.frontier_mem (parent i a) j ha
      exact ⟨hr, hl.trans (parent_lt i a).le⟩
    · obtain ⟨hr,hl⟩ := G.frontier_mem (parent i b) j hb
      exact ⟨hr, hl.trans (parent_lt i b).le⟩
  | ur a b =>
    rw [h, mem_singleton] at hj
    subst j
    simp [isReduction,h]
termination_by i.val
decreasing_by all_goals exact parent_lt _ _

theorem children_mem (G : DAG E L n) {i j : Fin n} (hj : j ∈ G.children i) :
    G.isReduction j = true ∧ j.val < i.val := by
  cases h : G.rule i with
  | ax => simp [children,h] at hj
  | res a b v => simp [children,h] at hj
  | ur a b =>
    have hf : j ∈ G.frontier (parent i a) := by simpa only [children,h] using hj
    obtain ⟨hr,hl⟩ := G.frontier_mem _ _ hf
    exact ⟨hr,hl.trans_lt (parent_lt i a)⟩

variable [DecidableEq E] [DecidableEq L]

theorem frontier_truth (G : DAG E L n) {M : Matrix E L} (wf : G.Valid M)
    (i : Fin n) (a : Var E L → Bit) (ha : TrueMatrix M a)
    (cut : ∀ j ∈ G.frontier i, TrueClause (G.clause j) a) :
    TrueClause (G.clause i) a := by
  have rule := wf i
  cases h : G.rule i with
  | ax =>
    rw [h] at rule
    exact ha _ rule.1
  | res p q v =>
    rw [h] at rule
    have hel : ∀ j ∈ G.frontier (parent i p), TrueClause (G.clause j) a := by
      intro j hj
      apply cut j
      rw [frontier,h]
      exact mem_union_left _ hj
    have her : ∀ j ∈ G.frontier (parent i q), TrueClause (G.clause j) a := by
      intro j hj
      apply cut j
      rw [frontier,h]
      exact mem_union_right _ hj
    rw [rule.2.2.2.2]
    exact eval_resolution (G.frontier_truth wf (parent i p) a ha hel)
      (G.frontier_truth wf (parent i q) a ha her)
  | ur p b =>
    exact cut i (by rw [frontier,h]; exact mem_singleton_self _)
termination_by i.val
decreasing_by all_goals exact parent_lt _ _

def value (G : DAG E L n) (i : Fin n) : Bit :=
  match G.rule i with
  | .ur _ b => flip b
  | _ => 0

theorem reduction_early (G : DAG E L n) {M : Matrix E L} (wf : G.Valid M)
    {i : Fin n} (hr : G.isReduction i = true) : IsEarly (G.clause i) := by
  have wi := wf i
  cases h : G.rule i with
  | ax => simp [isReduction,h] at hr
  | res a b v => simp [isReduction,h] at hr
  | ur a b =>
    rw [h] at wi
    exact wi.1

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem sink_cover (G : DAG E L n) (P : Problem E L V) (proj : P.Projection)
    (wf : G.Valid P.matrix) (sink : Fin n) (empty : G.clause sink = ∅) (x : V) :
    ∃ j ∈ G.frontier sink, P.tests (cutTest (G.clause j)) x := by
  classical
  by_contra! nh
  obtain ⟨t,ht⟩ := (proj (P.early x) (flip (P.response x))).mpr
    ⟨x,rfl,flip_ne (P.response x)⟩
  have hT := G.frontier_truth wf sink _ ht (fun j hj => by
    have he := G.reduction_early wf (G.frontier_mem sink j hj).1
    exact not_not.mp (fun hf => nh j hj ((cutTest_iff P he x _ t).mpr hf)))
  rw [empty] at hT
  obtain ⟨l,hl,_⟩ := hT
  exact notMem_empty _ hl

theorem children_cover (G : DAG E L n) (P : Problem E L V) (proj : P.Projection)
    (wf : G.Valid P.matrix) {i : Fin n} (hr : G.isReduction i = true)
    (x : V) (hx : P.tests (cutTest (G.clause i)) x) (hw : P.response x ≠ G.value i) :
    ∃ j ∈ G.children i, P.tests (cutTest (G.clause j)) x := by
  classical
  cases h : G.rule i with
  | ax => simp [isReduction,h] at hr
  | res a b v => simp [isReduction,h] at hr
  | ur a b =>
    rw [children,h]
    rw [value,h] at hw
    have wi := wf i
    rw [h] at wi
    by_contra! nh
    obtain ⟨t,ht⟩ := (proj (P.early x) (flip b)).mpr ⟨x,rfl,Ne.symm hw⟩
    have hT := G.frontier_truth wf (parent i a) _ ht (fun j hj => by
      have he := G.reduction_early wf (G.frontier_mem _ j hj).1
      exact not_not.mp (fun hf => nh j hj ((cutTest_iff P he x _ t).mpr hf)))
    rw [wi.2] at hT
    obtain ⟨l,hl,hl'⟩ := hT
    rcases mem_insert.mp hl with rfl | hl
    · exact flip_ne b hl'
    · exact (cutTest_iff P wi.1 x _ t).mp hx ⟨l,hl,hl'⟩

end DAG
end TreeQRes
