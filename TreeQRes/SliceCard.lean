module

public import TreeQRes.Affine

@[expose] public noncomputable section

namespace TreeQRes.Problem

open Finset LinearMap

variable {E L V : Type} [DecidableEq E] [AddCommGroup V] [Module Bit V] [Fintype V]
variable (P : Problem E L V)

local instance : Module.Finite Bit V := finite_module V

omit [Fintype V] [DecidableEq E] in
lemma basis_query (J : Finset E) :
    ∃ B : Finset E, B ⊆ J ∧ LinearIndependent Bit (fun i : B => P.rows i.1) ∧
      (P.query B).ker = (P.query J).ker := by
  classical
  have h0 : LinearIndepOn Bit P.rows (∅ : Set E) := linearIndepOn_empty _ _
  obtain ⟨s, hsj, _, hs, hli⟩ :=
    exists_linearIndepOn_extension h0 (Set.empty_subset (J : Set E))
  let B := J.filter (fun i => i ∈ s)
  have he : (B : Set E) = s := by
    ext i
    simp only [B, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨And.right, fun h => ⟨hsj h, h⟩⟩
  have hl : LinearIndepOn Bit P.rows (B : Set E) := he ▸ hli
  refine ⟨B, Finset.filter_subset _ _, hl, ?_⟩
  ext x
  simp only [mem_ker, query, LinearMap.pi_apply, funext_iff, Pi.zero_apply]
  constructor
  · intro hx i
    have zero (b : V →ₗ[Bit] Bit) (hb : b ∈ Submodule.span Bit (P.rows '' s)) :
        b x = 0 := by
      induction hb using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨j, hj, rfl⟩ := ha
        exact hx ⟨j, by change j ∈ (B : Set E); rwa [he]⟩
      | zero => rfl
      | add _ _ _ _ e f => simp [e,f]
      | smul _ _ _ e => simp [e]
    exact zero _ (hs (Set.mem_image_of_mem P.rows i.prop))
  · intro hx i
    exact hx ⟨i.1, Finset.filter_subset _ _ i.prop⟩

def testVars (T : Finset (E × Bit)) : Finset E := T.image Prod.fst

lemma slice_fibre {T : Finset (E × Bit)} {p : V} (hp : p ∈ P.slice T) (x : V) :
    x ∈ P.slice T ↔ P.query (testVars T) x = P.query (testVars T) p := by
  constructor
  · intro hx
    funext i
    obtain ⟨l, hl, e⟩ := Finset.mem_image.mp i.prop
    change l.1 = i.1 at e
    change P.rows i.1 x = P.rows i.1 p
    have h := (P.mem_slice.mp hx l hl).trans (P.mem_slice.mp hp l hl).symm
    unfold early at h
    exact e ▸ add_right_cancel h
  · intro eq
    apply P.mem_slice.mpr
    intro l hl
    have h := congrFun eq ⟨l.1, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩
    change P.rows l.1 x = P.rows l.1 p at h
    simpa [early, h] using P.mem_slice.mp hp l hl

/-- A constant-response slice has at least the shortest-word codimension. -/
lemma mono_card {T : Finset (E × Bit)} {S : Finset E} (short : P.Shortest S)
    (mono : P.mono T) :
    (P.slice T).card ≤ 2 ^ (Module.finrank Bit V - S.card) := by
  classical
  by_cases hne : (P.slice T).Nonempty
  · obtain ⟨p,hp⟩ := hne
    let J := testVars T
    let K := (P.query J).ker
    have fibre (x : V) : x ∈ P.slice T ↔ P.query J x = P.query J p :=
      P.slice_fibre hp x
    have hker : K ≤ P.target.ker := by
      intro v hv
      have ev : P.query J v = 0 := hv
      have hmem : p + v ∈ P.slice T := (fibre _).mpr (by simp [map_add, ev])
      have h := mono (p + v) p hmem hp
      have h' : P.target v + (P.target p + P.offset) = 0 + (P.target p + P.offset) := by
        simpa [response, add_assoc, add_left_comm, add_comm] using h
      exact mem_ker.mpr (add_right_cancel h')
    obtain ⟨B,_,ind,eqK⟩ := P.basis_query J
    obtain ⟨U,hU⟩ := ker_word (fun i : B => P.rows i.1) P.target (eqK ▸ hker)
    let emb : B ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    have hword : (∑ i ∈ U.map emb, P.rows i) = P.target := by
      simpa [Finset.sum_map,emb] using hU.symm
    have hρ : S.card ≤ B.card := by
      have h1 := short.2 _ hword
      have h2 := Finset.card_le_univ U
      rw [Fintype.card_coe] at h2
      simpa using h1.trans (by simpa using h2)
    have sur := eval_independent_surj (fun i : B => P.rows i.1) ind
    change Function.Surjective (P.query B) at sur
    have hdim := (P.query B).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr sur, finrank_top, Module.finrank_pi, Fintype.card_coe, eqK] at hdim
    let equiv : K ≃ ↥(P.slice T) :=
      { toFun := fun v => ⟨p+v.1, (fibre _).2 (by
          have ev : P.query J v.1 = 0 := v.2
          simp [ev])⟩
        invFun := fun x => ⟨x.1-p, by
          have e := (fibre x.1).1 x.2
          change P.query J (x.1-p) = 0
          simp [e]⟩
        left_inv := fun v => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by simp) }
    rw [← Fintype.card_coe, ← Fintype.card_congr equiv, card_binary]
    exact Nat.pow_le_pow_right (by decide) (by change B.card + Module.finrank Bit K = _ at hdim; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

omit [DecidableEq E] in
lemma whole_side_card (nz : P.target ≠ 0) (b : Bit) :
    (P.side Finset.univ b).card = 2 ^ (Module.finrank Bit V - 1) := by
  have hbal := P.side_balanced (P.univ_not_mono nz) b
  rw [P.slice_empty] at hbal
  have hsum := P.side_partition Finset.univ b
  rw [← hbal, Finset.card_univ, card_binary] at hsum
  have pos : 0 < Module.finrank Bit V := by
    by_contra! hz
    have hn : Module.finrank Bit V = 0 := by omega
    rw [hn, pow_zero] at hsum
    omega
  have hend : Module.finrank Bit V = Module.finrank Bit V - 1 + 1 := by omega
  have hp : 2 ^ Module.finrank Bit V = 2 ^ (Module.finrank Bit V - 1) * 2 := by
    conv_lhs => rw [hend]
    rw [pow_succ]
  omega

end TreeQRes.Problem
