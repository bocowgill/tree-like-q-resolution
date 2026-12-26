module

public import TreeQRes.Propositional

@[expose] public noncomputable section

namespace TreeQRes

open Finset LinearMap
open scoped BigOperators

lemma finite_module (V : Type) [AddCommGroup V] [Module Bit V] [Finite V] :
    Module.Finite Bit V :=
  Module.Finite.of_fg_top ⟨(Set.toFinite Set.univ).toFinset, by simp⟩

local instance finiteModule (V : Type) [AddCommGroup V] [Module Bit V] [Finite V] :
    Module.Finite Bit V := finite_module V

lemma card_binary (V : Type) [AddCommGroup V] [Module Bit V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank Bit V := by
  rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]

section Linear
variable {V : Type} [AddCommGroup V] [Module Bit V] [Finite V]

/-- Evaluation on independent linear forms is onto. -/
lemma eval_independent_surj {I : Type} [Fintype I]
    (a : I → V →ₗ[Bit] Bit) (ha : LinearIndependent Bit a) :
    Function.Surjective (LinearMap.pi a) := by
  classical
  let B := Module.finBasis Bit V
  let M : _root_.Matrix I (Fin (Module.finrank Bit V)) Bit := fun i j => a i (B j)
  have hlin : LinearIndependent Bit M := by
    let e : (V →ₗ[Bit] Bit) ≃ₗ[Bit] (Fin (Module.finrank Bit V) → Bit) :=
      (B.constr Bit : (Fin (Module.finrank Bit V) → Bit) ≃ₗ[Bit] (V →ₗ[Bit] Bit)).symm
    have he : (fun i => e (a i)) = M := by
      funext i j
      exact B.constr_symm_apply Bit (a i) j
    rw [← he]
    exact ha.map' e.toLinearMap (LinearEquiv.ker e)
  intro y
  obtain ⟨xs, hx⟩ := LinearIndependent.mulVec_surjective hlin y
  refine ⟨∑ j, xs j • B j, ?_⟩
  ext i
  have hh := congrFun hx i
  simpa [LinearMap.pi_apply, Matrix.mulVec, dotProduct, M, mul_comm] using hh

omit [Finite V] in
lemma sum_filter_binary {I : Type} [Fintype I] (a : I → V →ₗ[Bit] Bit)
    (c : I → Bit) :
    ∑ i, c i • a i = ∑ i ∈ Finset.univ.filter (fun i => c i = 1), a i := by
  classical
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  rcases bit_cases (c i) with h | h <;> simp [h]

omit [Finite V] in
lemma ker_word {I : Type} [Fintype I] (a : I → V →ₗ[Bit] Bit)
    (q : V →ₗ[Bit] Bit) (h : (LinearMap.pi a).ker ≤ q.ker) :
    ∃ s : Finset I, q = ∑ i ∈ s, a i := by
  classical
  rw [LinearMap.ker_pi] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Bit).1
    (mem_span_of_iInf_ker_le_ker h)
  exact ⟨_, hc.symm.trans (sum_filter_binary a c)⟩

end Linear

namespace Problem

variable {E L V : Type} [DecidableEq E] [AddCommGroup V] [Module Bit V] [Fintype V]
variable (P : Problem E L V)

def query (J : Finset E) : V →ₗ[Bit] (J → Bit) :=
  LinearMap.pi (fun i : J => P.rows i.1)

omit [DecidableEq E] [Fintype V] in
lemma shortest_independent {S : Finset E} (short : P.Shortest S) :
    LinearIndependent Bit (fun i : S => P.rows i.1) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra notzero
  let A := Finset.univ.filter (fun j : S => c j = 1)
  let em : S ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let B := A.map em
  have z : ∑ j ∈ B, P.rows j = 0 := by
    rw [Finset.sum_map, ← sum_filter_binary]
    exact hc
  have sub : B ⊆ S := by
    intro j hj
    obtain ⟨t, _, h⟩ := Finset.mem_map.mp hj
    exact h ▸ t.prop
  have mem : (i : E) ∈ B := by
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (bit_cases (c i)).resolve_left notzero⟩, rfl⟩
  have hsum := Finset.sum_sdiff (f := P.rows) sub
  rw [z, add_zero, short.1] at hsum
  have n := short.2 _ hsum
  have hcard := Finset.card_sdiff_add_card_eq_card sub
  have hpos := Finset.card_pos.mpr ⟨_, mem⟩
  omega

omit [DecidableEq E] in
lemma early_surjective {S : Finset E} (short : P.Shortest S) :
    ∀ a : E → Bit, ∃ x : V, ∀ i ∈ S, P.early x i = a i := by
  let onto := eval_independent_surj (fun i : S => P.rows i.1) (P.shortest_independent short)
  intro a
  obtain ⟨x,hx⟩ := onto (fun i : S => a i - P.offsets i)
  exact ⟨x, fun i hi => by
    have h := congrFun hx ⟨i, hi⟩
    change P.rows i x = a i - P.offsets i at h
    simp [early,h]⟩

omit [DecidableEq E] in
lemma word_card_le_dim {S : Finset E} (short : P.Shortest S) :
    S.card ≤ Module.finrank Bit V := by
  have sur := eval_independent_surj (fun i : S => P.rows i.1) (P.shortest_independent short)
  change Function.Surjective (P.query S) at sur
  have h := (P.query S).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur, finrank_top, Module.finrank_pi, Fintype.card_coe] at h
  omega

omit [DecidableEq E] [Fintype V] in
lemma response_from_word {S : Finset E} (short : P.Shortest S) (x : V) :
    P.response x = (∑ i ∈ S, P.early x i) + (P.offset - ∑ i ∈ S, P.offsets i) := by
  rw [response, ← short.1, LinearMap.sum_apply]
  simp only [early, Finset.sum_add_distrib]
  abel

def tests (T : Finset (E × Bit)) (x : V) : Prop := ∀ l ∈ T, P.early x l.1 = l.2

def slice (T : Finset (E × Bit)) : Finset V :=
  open Classical in Finset.univ.filter (P.tests T)

omit [DecidableEq E] in
@[simp] lemma mem_slice {T : Finset (E × Bit)} {x : V} :
    x ∈ P.slice T ↔ P.tests T x := by classical simp [slice]

omit [DecidableEq E] in
@[simp] lemma slice_empty : P.slice ∅ = Finset.univ := by
  classical ext x; simp [tests]

open Classical in
lemma slice_union (T U : Finset (E × Bit)) :
    P.slice (T ∪ U) = P.slice T ∩ P.slice U := by
  classical
  ext x
  simp [tests, or_imp, forall_and]

def mono (T : Finset (E × Bit)) : Prop :=
  ∀ x y : V, x ∈ P.slice T → y ∈ P.slice T → P.response x = P.response y

def side (H : Finset V) (b : Bit) : Finset V :=
  open Classical in H.filter (fun x => P.response x = b)

omit [DecidableEq E] [Fintype V] in
@[simp] lemma mem_side {H : Finset V} {b : Bit} {x : V} :
    x ∈ P.side H b ↔ x ∈ H ∧ P.response x = b := by classical simp [side]

omit [DecidableEq E] [Fintype V] in
lemma side_partition (H : Finset V) (b : Bit) :
    (P.side H b).card + (P.side H (flip b)).card = H.card := by
  classical
  have he : P.side H (flip b) = H.filter (fun x => P.response x ≠ b) := by
    ext x
    simp only [mem_side, Finset.mem_filter]
    exact and_congr_right (fun _ => ⟨fun h e => flip_ne b (h.symm.trans e), eq_flip_of_ne⟩)
  rw [he, side, Finset.card_filter_add_card_filter_not]

omit [DecidableEq E] in
lemma side_balanced {T : Finset (E × Bit)} (h : ¬ P.mono T) (b : Bit) :
    (P.side (P.slice T) b).card = (P.side (P.slice T) (flip b)).card := by
  classical
  unfold mono at h
  push Not at h
  obtain ⟨x,y,hx,hy,hn⟩ := h
  let d := y - x
  have hr (l : E × Bit) (hl : l ∈ T) : P.rows l.1 d = 0 := by
    have hxl := P.mem_slice.mp hx l hl
    have hyl := P.mem_slice.mp hy l hl
    unfold early at hxl hyl
    simp [d, add_right_cancel (hyl.trans hxl.symm)]
  have hp : P.target d = 1 := by
    have ne0 : P.target d ≠ 0 := by
      intro h0
      exact hn (by simp [response, (sub_eq_zero.mp (by simpa [d] using h0)).symm])
    exact (bit_cases _).resolve_left ne0
  have tf (w : V) : P.response (w + d) = flip (P.response w) := by
    have a (a : Bit) : a + 1 = flip a := by
      rcases bit_cases a with h | h <;> subst a <;> decide
    rw [response, response, map_add, hp, add_right_comm (P.target w) 1 P.offset, a]
  have sat (w : V) : w + d ∈ P.slice T ↔ w ∈ P.slice T := by
    simp only [mem_slice, tests, early, map_add]
    exact ⟨fun h l hl => by simpa [hr l hl] using h l hl, fun h l hl => by
      simpa [hr l hl] using h l hl⟩
  apply Finset.card_bij (fun w _ => w + d)
  · intro w hw
    rw [mem_side] at hw ⊢
    exact ⟨sat w |>.2 hw.1, by rw [tf, hw.2]⟩
  · intro _ _ _ _ he
    exact add_right_cancel he
  · intro w hw
    refine ⟨w - d, ?_, sub_add_cancel _ _⟩
    rw [mem_side] at hw ⊢
    have q := tf (w - d)
    rw [sub_add_cancel, hw.2] at q
    exact ⟨(sat _).mp (by simpa using hw.1), by simpa using (congrArg flip q).symm⟩

omit [DecidableEq E] in
lemma univ_not_mono (nz : P.target ≠ 0) : ¬ P.mono ∅ := by
  intro all
  apply nz
  ext x
  have e := all x 0 (by simp) (by simp)
  simpa [response] using e

end Problem
end TreeQRes
