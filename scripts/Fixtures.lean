module

import TreeQRes

namespace TreeQRes

open Finset

instance {E L : Type} [DecidableEq E] [DecidableEq L] (C : Clause E L)
    (v : Var E L → Bit) : Decidable (TrueClause C v) := by
  unfold TrueClause
  infer_instance

instance {E L : Type} [DecidableEq E] [DecidableEq L] (M : Matrix E L)
    (v : Var E L → Bit) : Decidable (TrueMatrix M v) := by
  unfold TrueMatrix
  infer_instance

instance {E L V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
    (P : Problem E L V) (a : E → Bit) (x : V) : Decidable (P.early x = a) :=
  decidable_of_iff (∀ i, P.early x i = a i) funext_iff.symm

/-- The early coordinate is x+1 while the target is x. The matrix permits
precisely z=x+1. This forces the upper proof to account for the offset. -/
def offsetExample : Problem Unit Empty Bit where
  rows := fun _ => LinearMap.id
  offsets := fun _ => 1
  target := LinearMap.id
  offset := 0
  matrix := {{(.early (), 0), (.z, 1)}, {(.early (), 1), (.z, 0)}}

lemma offset_wf : ∀ C ∈ offsetExample.matrix, Proper C := by
  intro C h
  simp only [offsetExample, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> unfold Proper <;> decide

lemma offset_projection : offsetExample.Projection := by
  intro a z
  rcases bit_cases (a ()) with h | h <;>
    have ha : a = fun _ => _ := funext (fun i => by cases i; exact h) <;>
    rcases bit_cases z with e | e <;> rw [ha, e] <;> decide

lemma offset_nonzero : offsetExample.target ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h 1
  exact one_ne_zero e

lemma offset_shortest : offsetExample.Shortest {()} := by
  constructor
  · simp [offsetExample]
  · intro T ht
    by_cases h : T.Nonempty
    · simpa using Finset.card_pos.mpr h
    · have eq := Finset.not_nonempty_iff_eq_empty.mp h
      rw [eq, Finset.sum_empty] at ht
      exact (offset_nonzero ht.symm).elim

example : offsetExample.minimum 2 :=
  exact_tree_reductions offsetExample {()} offset_shortest offset_nonzero
    offset_wf offset_projection

example : ¬ Proof offsetExample.matrix ∅ 1 := by
  intro h
  have bad := (exact_tree_reductions offsetExample {()} offset_shortest offset_nonzero
    offset_wf offset_projection).2 1 h
  norm_num at bad

/-- A fixed matrix with two independent features and no late variables. -/
def twoRows (i : Bool) : (Bit × Bit) →ₗ[Bit] Bit :=
  if i then LinearMap.snd Bit Bit Bit else LinearMap.fst Bit Bit Bit

def parityExample : Problem Bool Empty (Bit × Bit) where
  rows := twoRows
  offsets := fun _ => 0
  target := twoRows false + twoRows true
  offset := 0
  matrix :=
    {{(.early false, 1), (.early true, 1), (.z, 1)},
     {(.early false, 1), (.early true, 0), (.z, 0)},
     {(.early false, 0), (.early true, 1), (.z, 0)},
     {(.early false, 0), (.early true, 0), (.z, 1)}}

lemma parity_wf : ∀ C ∈ parityExample.matrix, Proper C := by
  intro C h
  simp only [parityExample, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> unfold Proper <;> decide

lemma parity_projection : parityExample.Projection := by
  intro a z
  have normalize : a = fun i => if i then a true else a false := by
    funext i
    cases i <;> rfl
  rw [normalize]
  rcases bit_cases (a false) with h0 | h0 <;>
    rcases bit_cases (a true) with h1 | h1 <;>
    rcases bit_cases z with e | e <;>
    rw [h0,h1,e] <;> decide

lemma parity_nonzero : parityExample.target ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (1,0)
  exact one_ne_zero e

lemma parity_shortest : parityExample.Shortest (Finset.univ : Finset Bool) := by
  have whole : (Finset.univ : Finset Bool) = {true,false} := by decide
  refine ⟨?_, ?_⟩
  · rw [whole, Finset.sum_insert (by decide), Finset.sum_singleton]
    exact add_comm _ _
  · intro T ht
    have eval0 := LinearMap.congr_fun ht (1,0)
    have eval1 := LinearMap.congr_fun ht (0,1)
    fin_cases T <;>
      first
      | decide
      | exact (by decide : (0 : Bit) ≠ 1) eval0 |>.elim
      | exact (by decide : (0 : Bit) ≠ 1) eval1 |>.elim

example : parityExample.minimum 3 :=
  exact_tree_reductions parityExample Finset.univ parity_shortest parity_nonzero
    parity_wf parity_projection

example : ¬ Existential (Var.z : Var Unit Unit) := by
  simp [Existential]

example : ¬ IsEarly ({(.late (), 0)} : Clause Unit Unit) := by
  intro h
  obtain ⟨_,e⟩ := h _ (Finset.mem_singleton_self _)
  cases e

end TreeQRes
