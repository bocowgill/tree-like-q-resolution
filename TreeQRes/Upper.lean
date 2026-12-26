module

public import TreeQRes.Affine

@[expose] public noncomputable section

namespace TreeQRes

open Finset
open scoped BigOperators

variable {E L : Type} [DecidableEq E] [DecidableEq L]

def pattern (S : Finset E) (a : E → Bit) : Clause E L :=
  S.image (fun i => (Var.early i, flip (a i)))

lemma mem_pattern {S : Finset E} {a : E → Bit} {l : Var E L × Bit} :
    l ∈ pattern S a ↔ ∃ i ∈ S, l = (.early i, flip (a i)) := by
  simp only [pattern, Finset.mem_image, eq_comm]

lemma edit_pattern {S : Finset E} {a : E → Bit} {i : E} (hi : i ∉ S) (b : Bit) :
    (pattern (L := L) (insert i S) (Function.update a i b)) =
      insert (.early i, flip b) (pattern S a) := by
  rw [pattern, Finset.image_insert, Function.update_self, pattern]
  congr 1
  apply Finset.image_congr
  intro j hj
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  simp [Function.update_of_ne ne]

lemma proper_pattern (S : Finset E) (a : E → Bit) : Proper (pattern (L := L) S a) := by
  intro v ⟨h0,h1⟩
  obtain ⟨i,_,e0⟩ := mem_pattern.mp h0
  obtain ⟨j,_,e1⟩ := mem_pattern.mp h1
  have e : Var.early (L := L) i = .early j :=
    (congrArg Prod.fst e0).symm.trans (congrArg Prod.fst e1)
  have hij : i = j := Var.early.inj e
  subst j
  exact (by decide : (0 : Bit) ≠ 1) ((congrArg Prod.snd e0).trans (congrArg Prod.snd e1).symm)

lemma proper_with_z (S : Finset E) (a : E → Bit) (b : Bit) :
    Proper (insert (Var.z, b) (pattern (L := L) S a)) := by
  intro v ⟨h0,h1⟩
  rcases Finset.mem_insert.mp h0 with e0 | t0 <;> rcases Finset.mem_insert.mp h1 with e1 | t1
  · exact (by decide : (0 : Bit) ≠ 1)
      ((congrArg Prod.snd e0).trans (congrArg Prod.snd e1).symm)
  · obtain ⟨i,_,e⟩ := mem_pattern.mp t1
    have h : v = .z := congrArg Prod.fst e0
    rw [h] at e
    cases (congrArg Prod.fst e : Var.z = Var.early i)
  · obtain ⟨i,_,e⟩ := mem_pattern.mp t0
    have h : v = .z := congrArg Prod.fst e1
    rw [h] at e
    cases (congrArg Prod.fst e : Var.z = Var.early i)
  · exact proper_pattern S a v ⟨t0,t1⟩

lemma pattern_early (S : Finset E) (a : E → Bit) : IsEarly (pattern (L := L) S a) := by
  intro l hl
  obtain ⟨i,_,rfl⟩ := mem_pattern.mp hl
  exact ⟨i,rfl⟩

lemma resolve_insert {M : Matrix E L} {C D : Clause E L} {v : Var E L} {i j : ℕ}
    (ex : Existential v) (hC : (v,1) ∉ C) (hD : (v,0) ∉ D) (hp : Proper (C ∪ D))
    (p : Proof M (insert (v,1) C) i) (q : Proof M (insert (v,0) D) j) :
    Proof M (C ∪ D) (i+j) := by
  have h : resolvent (insert (v,1) C) (insert (v,0) D) v = C ∪ D := by
    simp [resolvent, hC, hD]
  have step := Proof.res ex (Finset.mem_insert_self _ C) (Finset.mem_insert_self _ D)
    (h.symm ▸ hp) p q
  exact h ▸ step

lemma outside_pattern {S : Finset E} (a : E → Bit) {i : E} (hi : i ∉ S)
    (b : Bit) : ((Var.early (L := L) i),b) ∉ pattern S a := by
  intro h
  obtain ⟨j,hj,e⟩ := mem_pattern.mp h
  exact hi ((Var.early.inj (congrArg Prod.fst e)).symm ▸ hj)

def negZ (C : Clause E L) : Clause E L := insert (.z, 0) C

lemma proper_negZ (S : Finset E) (a : E → Bit) : Proper (negZ (pattern (L := L) S a)) :=
  proper_with_z S a 0

lemma merge_negZ {M : Matrix E L} {S : Finset E} {i : E} (hi : i ∉ S) (a : E → Bit)
    {r s : ℕ} (p : Proof M (insert (.early i, 1) (negZ (pattern S a))) r)
    (q : Proof M (insert (.early i, 0) (negZ (pattern S a))) s) :
    Proof M (negZ (pattern S a)) (r+s) := by
  have absent (b : Bit) : (Var.early i,b) ∉ negZ (pattern (L := L) S a) := by
    simp [negZ, outside_pattern a hi b]
  have proper : Proper (negZ (pattern (L := L) S a) ∪ negZ (pattern S a)) := by
    simpa only [Finset.union_idempotent] using proper_negZ S a
  simpa only [Finset.union_idempotent] using
    resolve_insert (by simp [Existential]) (absent 1) (absent 0) proper p q

/-- Resolve all binary patterns, carrying the common negative z literal. -/
theorem assemble {M : Matrix E L} (S : Finset E) (k : ℕ)
    (leaves : ∀ a : E → Bit, Proof M (negZ (pattern S a)) k) :
    Proof M (negZ ∅) (2 ^ S.card * k) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
      simpa [pattern] using leaves (fun _ => 0)
  | @insert i S hi ih =>
      have h (a : E → Bit) : Proof M (negZ (pattern S a)) (k+k) := by
        have x := leaves (Function.update a i 0)
        have y := leaves (Function.update a i 1)
        rw [edit_pattern hi, flip_zero, negZ, Finset.insert_comm] at x
        rw [edit_pattern hi, flip_one, negZ, Finset.insert_comm] at y
        exact merge_negZ hi a x y
      convert ih (k+k) h using 1
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      ring

namespace Problem

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
variable [Fintype E] [Fintype L] (P : Problem E L V)

def label (S : Finset E) (a : E → Bit) : Bit :=
  (∑ i ∈ S, a i) + (P.offset - ∑ i ∈ S, P.offsets i)

omit [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L] [Fintype V] in
lemma response_label {S : Finset E} (short : P.Shortest S) {a : E → Bit} {x : V}
    (agree : ∀ i ∈ S, P.early x i = a i) : P.response x = P.label S a := by
  rw [P.response_from_word short x, label, Finset.sum_congr rfl agree]

omit [DecidableEq L] [Fintype L] [Fintype E] [Fintype V] in
lemma change_label {S : Finset E} {a : E → Bit} {i : E} (hi : i ∈ S) {b : Bit}
    (diff : b ≠ a i) :
    P.label S (Function.update a i b) ≠ P.label S a := by
  have agree (j : E) (hj : j ∈ S.erase i) : Function.update a i b j = a j :=
    Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  intro h
  have e1 := Finset.sum_erase_add S (Function.update a i b) hi
  have e2 := Finset.sum_erase_add S a hi
  rw [Finset.sum_congr rfl agree, Function.update_self] at e1
  unfold label at h
  rw [← e1, ← e2] at h
  exact diff (add_left_cancel (add_right_cancel h))

theorem exact_leaf {S : Finset E} (short : P.Shortest S)
    (wf : ∀ C ∈ P.matrix, Proper C) (proj : P.Projection) (a : E → Bit) :
    Proof P.matrix (insert (.z, flip (P.label S a)) (pattern S a)) 0 := by
  let c := P.label S a
  let B : Clause E L := insert (.z, flip c) (pattern S a)
  have entails (t : Var E L → Bit) (hm : TrueMatrix P.matrix t) : TrueClause B t := by
    by_contra hn
    have agree (i : E) (hi : i ∈ S) : t (.early i) = a i := by
      by_contra hne
      exact hn ⟨(.early i, flip (a i)), Finset.mem_insert_of_mem
        (mem_pattern.mpr ⟨i,hi,rfl⟩), eq_flip_of_ne hne⟩
    have hz : t .z = c := by
      by_contra he
      exact hn ⟨_, Finset.mem_insert_self _ _, eq_flip_of_ne he⟩
    have eq : assignment (fun i => t (.early i)) (t .z) (fun j => t (.late j)) = t := by
      funext v
      cases v <;> rfl
    obtain ⟨x,hx,he⟩ := (proj _ _).mp ⟨_, eq.symm ▸ hm⟩
    exact he ((P.response_label short (fun i hi => (congrFun hx i).trans (agree i hi))) ▸ hz)
  obtain ⟨C,hsub,hp⟩ := protected_subclause wf B (proper_with_z S a _)
    ⟨_, Finset.mem_insert_self _ _⟩ entails
  have alone (l : Var E L × Bit) (hl : l ∈ B) :
      ∃ v : Var E L → Bit, TrueMatrix P.matrix v ∧
        ∀ l' ∈ B, v l'.1 = l'.2 → l' = l := by
    rcases Finset.mem_insert.mp hl with rfl | he
    · obtain ⟨x,hx⟩ := P.early_surjective short a
      obtain ⟨t,ht⟩ := (proj (P.early x) (flip c)).mpr ⟨x,rfl,by
        rw [P.response_label short hx]; exact flip_ne c⟩
      refine ⟨_,ht,?_⟩
      intro l' hl' hv
      rcases Finset.mem_insert.mp hl' with eq | he
      · exact eq
      · obtain ⟨i,hi,rfl⟩ := mem_pattern.mp he
        exact (flip_ne (a i) (hv.symm.trans (hx i hi))).elim
    · obtain ⟨i,hi,rfl⟩ := mem_pattern.mp he
      let a' := Function.update a i (flip (a i))
      obtain ⟨x,hx⟩ := P.early_surjective short a'
      obtain ⟨t,ht⟩ := (proj (P.early x) c).mpr ⟨x,rfl,by
        rw [P.response_label short hx]
        exact (P.change_label hi (flip_ne (a i))).symm⟩
      refine ⟨_,ht,?_⟩
      intro l' hl' hv
      rcases Finset.mem_insert.mp hl' with rfl | he
      · exact (flip_ne c hv.symm).elim
      · obtain ⟨j,hj,rfl⟩ := mem_pattern.mp he
        by_cases eq : j = i
        · simp [eq]
        · have e : P.early x j = a j := by simpa [a',Function.update_of_ne eq] using hx j hj
          exact (flip_ne (a j) (hv.symm.trans e)).elim
  have eq : C = B := by
    refine Finset.Subset.antisymm hsub ?_
    intro l hl
    obtain ⟨v,hv,only⟩ := alone l hl
    obtain ⟨j,hj,hjv⟩ := hp.true_of_zero rfl hv
    exact (only j (hsub hj) hjv) ▸ hj
  change Proof P.matrix B 0
  exact eq ▸ hp

theorem upper {S : Finset E} (short : P.Shortest S) (nz : P.target ≠ 0)
    (wf : ∀ C ∈ P.matrix, Proper C) (proj : P.Projection) :
    Proof P.matrix ∅ (2 ^ (S.card - 1) + 1) := by
  classical
  have nonempty : S.Nonempty := by
    by_contra he
    have eq := Finset.not_nonempty_iff_eq_empty.mp he
    exact nz (by simpa [eq] using short.1.symm)
  obtain ⟨i,hi⟩ := nonempty
  let T := S.erase i
  have ni : i ∉ T := by simp [T]
  have eqS : insert i T = S := Finset.insert_erase hi
  have leaves (a : E → Bit) : Proof P.matrix (negZ (pattern T a)) 1 := by
    let a0 := Function.update a i 0
    let a1 := Function.update a i 1
    let c0 := P.label S a0
    let c1 := P.label S a1
    let C : Clause E L := pattern T a
    have p0 := P.exact_leaf short wf proj a0
    have p1 := P.exact_leaf short wf proj a1
    have e0 : pattern (L := L) S a0 = insert (.early i, 1) C := by
      change pattern (L := L) S (Function.update a i 0) = _
      rw [← eqS, edit_pattern ni, flip_zero]
    have e1 : pattern (L := L) S a1 = insert (.early i, 0) C := by
      change pattern (L := L) S (Function.update a i 1) = _
      rw [← eqS, edit_pattern ni, flip_one]
    rw [e0] at p0
    rw [e1] at p1
    have diff : c1 ≠ c0 := by
      have u : Function.update a0 i 1 = a1 := by simp [a0,a1]
      have p := P.change_label (a := a0) hi (b := 1) (by simp [a0])
      rwa [u] at p
    have proper : Proper (negZ C) := proper_negZ T a
    have absent (b : Bit) : (Var.early i,b) ∉ negZ C := by
      simp [negZ,C,outside_pattern a ni b]
    have zfree (b : Bit) : (Var.early i,b) ∉ C := outside_pattern a ni b
    have union1 : C ∪ negZ C = negZ C := Finset.union_eq_right.mpr (Finset.subset_insert _ _)
    have union2 : negZ C ∪ C = negZ C := Finset.union_eq_left.mpr (Finset.subset_insert _ _)
    change Proof P.matrix (insert (.z, flip c0) (insert (.early i, 1) C)) 0 at p0
    change Proof P.matrix (insert (.z, flip c1) (insert (.early i, 0) C)) 0 at p1
    rcases bit_cases c0 with h | h
    · have h1 : c1 = 1 := (bit_cases _).resolve_left (fun t => diff (t.trans h.symm))
      rw [h, flip_zero] at p0
      rw [h1, flip_one, Finset.insert_comm] at p1
      have red : Proof P.matrix (insert (.early i, 1) C) 1 :=
        Proof.ur (by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hm
          · exact ⟨i,rfl⟩
          · exact pattern_early T a l hm) p0
      exact union1 ▸ resolve_insert (by simp [Existential]) (zfree 1) (absent 0)
        (union1.symm ▸ proper) red p1
    · have h1 : c1 = 0 := (bit_cases _).resolve_right (fun t => diff (t.trans h.symm))
      rw [h, flip_one, Finset.insert_comm] at p0
      rw [h1, flip_zero] at p1
      have red : Proof P.matrix (insert (.early i, 0) C) 1 :=
        Proof.ur (by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hm
          · exact ⟨i,rfl⟩
          · exact pattern_early T a l hm) p1
      exact union2 ▸ resolve_insert (by simp [Existential]) (absent 1) (zfree 0)
        (union2.symm ▸ proper) p0 red
  have h := assemble T 1 leaves
  rw [Nat.mul_one, Finset.card_erase_of_mem hi] at h
  exact Proof.ur (by simp [IsEarly]) h

end Problem
end TreeQRes
