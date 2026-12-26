module

public import TreeQRes.Definitions

@[expose] public section

namespace TreeQRes

lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : Bit, x = 0 ∨ x = 1) x

def flip (x : Bit) : Bit := 1 - x

@[simp] lemma flip_zero : flip 0 = 1 := by decide
@[simp] lemma flip_one : flip 1 = 0 := by decide
@[simp] lemma flip_flip (x : Bit) : flip (flip x) = x := by
  rcases bit_cases x with h | h <;> simp [h]

lemma flip_ne (x : Bit) : flip x ≠ x := by
  rcases bit_cases x with h | h <;> simp [h]

lemma eq_flip_of_ne {x y : Bit} (h : x ≠ y) : x = flip y := by
  rcases bit_cases x with hx | hx <;> rcases bit_cases y with hy | hy <;> simp_all

section Clauses
variable {E L : Type} [DecidableEq E] [DecidableEq L]
variable {C D : Clause E L}

omit [DecidableEq E] [DecidableEq L] in
lemma proper_subset (h : C ⊆ D) (p : Proper D) : Proper C :=
  fun v t => p v ⟨h t.1, h t.2⟩

lemma eval_resolution {v : Var E L} {a : Var E L → Bit}
    (hC : TrueClause C a) (hD : TrueClause D a) :
    TrueClause (resolvent C D v) a := by
  obtain ⟨l, hm, hv⟩ := hC
  by_cases eq : l = (v, 1)
  · obtain ⟨l', hm', hv'⟩ := hD
    refine ⟨l', Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hm'⟩), hv'⟩
    intro e
    rw [eq] at hv
    rw [e] at hv'
    change a v = 1 at hv
    change a v = 0 at hv'
    exact (by decide : (0 : Bit) ≠ 1) (hv'.symm.trans hv)
  · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq, hm⟩), hv⟩

lemma Proof.true_of_zero {M : Matrix E L} {C : Clause E L} {n : ℕ}
    (p : Proof M C n) (h : n = 0) {a : Var E L → Bit} (hm : TrueMatrix M a) :
    TrueClause C a := by
  induction p with
  | ax mem _ => exact hm _ mem
  | res _ _ _ _ _ _ ihc ihd => exact eval_resolution (ihc (by omega)) (ihd (by omega))
  | ur _ _ _ => omega

variable [Fintype E] [Fintype L]

/-- The clause excluding a pattern on the complement of the free variables U. -/
def block (U : Finset (Var E L)) (a : Var E L → Bit) : Clause E L :=
  ((Finset.univ : Finset (Var E L)) \ U).image (fun v => (v, flip (a v)))

@[simp] lemma mem_block {U : Finset (Var E L)} {a : Var E L → Bit}
    {l : Var E L × Bit} : l ∈ block U a ↔ l.1 ∉ U ∧ l.2 = flip (a l.1) := by
  rcases l with ⟨v,b⟩
  unfold block
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨w, h, rfl, hh⟩
    exact ⟨h, hh.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨v, h, rfl, rfl⟩

lemma proper_block (U : Finset (Var E L)) (a : Var E L → Bit) :
    Proper (block U a) := by
  intro v h
  exact (by decide : (0 : Bit) ≠ 1) ((mem_block.mp h.1).2.trans (mem_block.mp h.2).2.symm)

lemma agrees_block {U : Finset (Var E L)} {a b : Var E L → Bit}
    (h : ∀ v ∉ U, a v = b v) : ¬ TrueClause (block U b) a := by
  rintro ⟨l, hl, hv⟩
  obtain ⟨hU, hb⟩ := mem_block.mp hl
  exact flip_ne (b l.1) (hb.symm.trans (hv.symm.trans (h l.1 hU)))

lemma block_branch {U : Finset (Var E L)} {a : Var E L → Bit}
    {v : Var E L} {b : Bit} {l : Var E L × Bit}
    (hl : l ∈ block U (Function.update a v b)) :
    l = (v, flip b) ∨ l ∈ block (insert v U) a := by
  obtain ⟨hU, hbit⟩ := mem_block.mp hl
  by_cases e : l.1 = v
  · exact Or.inl (Prod.ext e (by simpa [e] using hbit))
  · exact Or.inr (mem_block.mpr ⟨by simp [e, hU], by
      simpa [Function.update_of_ne e] using hbit⟩)

/-- Split unprotected variables. Keep a falsified initial clause at each
leaf, then keep a pivot-free branch or resolve the two branches. -/
theorem derive_blocker {M : Matrix E L} (wf : ∀ C ∈ M, Proper C)
    (U : Finset (Var E L)) (hU : ∀ v ∈ U, Existential v)
    (b : Var E L → Bit)
    (no : ∀ a : Var E L → Bit, (∀ v ∉ U, a v = b v) → ¬ TrueMatrix M a) :
    ∃ C : Clause E L, C ⊆ block U b ∧ Proof M C 0 := by
  classical
  induction U using Finset.induction_on generalizing b with
  | empty =>
      have h := no b (fun _ _ => rfl)
      unfold TrueMatrix at h
      push Not at h
      obtain ⟨C, hm, hf⟩ := h
      refine ⟨C, ?_, .ax hm (wf C hm)⟩
      intro l hl
      exact mem_block.mpr ⟨by simp, eq_flip_of_ne fun e => hf ⟨l, hl, e.symm⟩⟩
  | @insert v U hv ih =>
      have ex := hU v (Finset.mem_insert_self v U)
      have bstep (k : Bit) : ∀ a : Var E L → Bit,
          (∀ w ∉ U, a w = Function.update b v k w) → ¬ TrueMatrix M a := by
        intro a h
        apply no a
        intro w hw
        have hn : w ≠ v ∧ w ∉ U := by simpa using hw
        simpa [Function.update_of_ne hn.1] using h w hn.2
      obtain ⟨C, hc, pc⟩ := ih (fun v h => hU v (Finset.mem_insert_of_mem h)) _ (bstep 0)
      obtain ⟨D, hd, pd⟩ := ih (fun v h => hU v (Finset.mem_insert_of_mem h)) _ (bstep 1)
      have hC {l : Var E L × Bit} (hm : l ∈ C) (hn : l ≠ (v, 1)) :
          l ∈ block (insert v U) b := by
        rcases block_branch (hc hm) with e | h
        · exact (hn (by simpa using e)).elim
        · exact h
      have hD {l : Var E L × Bit} (hm : l ∈ D) (hn : l ≠ (v, 0)) :
          l ∈ block (insert v U) b := by
        rcases block_branch (hd hm) with e | h
        · exact (hn (by simpa using e)).elim
        · exact h
      by_cases eC : (v, 1) ∈ C
      · by_cases eD : (v, 0) ∈ D
        · have hsub : resolvent C D v ⊆ block (insert v U) b := by
            intro l hl
            rcases Finset.mem_union.mp hl with hm | hm
            · exact hC (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1
            · exact hD (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1
          exact ⟨_, hsub, Proof.res ex eC eD
            (proper_subset hsub (proper_block _ _)) pc pd⟩
        · exact ⟨D, fun _ hm => hD hm (fun e => eD (e ▸ hm)), pd⟩
      · exact ⟨C, fun _ hm => hC hm (fun e => eC (e ▸ hm)), pc⟩

/-- The target includes z, so the proof never pivots on z. -/
theorem protected_subclause {M : Matrix E L} (wf : ∀ C ∈ M, Proper C)
    (B : Clause E L) (hB : Proper B) (hz : ∃ b : Bit, (.z, b) ∈ B)
    (entails : ∀ a, TrueMatrix M a → TrueClause B a) :
    ∃ C : Clause E L, C ⊆ B ∧ Proof M C 0 := by
  classical
  let W := B.image Prod.fst
  let a : Var E L → Bit := fun v => if (v, 0) ∈ B then 1 else 0
  let U := (Finset.univ : Finset (Var E L)) \ W
  have hz' : Var.z ∈ W := by
    obtain ⟨b, hb⟩ := hz
    exact Finset.mem_image.mpr ⟨(.z, b), hb, rfl⟩
  have hW : ∀ v, v ∉ U ↔ v ∈ W := by intro v; simp [U]
  have block_eq : block U a = B := by
    ext l
    rcases l with ⟨v, b⟩
    rw [mem_block, hW]
    by_cases h : (v, 0) ∈ B
    · simp only [a, h, ite_true, flip_one]
      constructor
      · rintro ⟨_, e⟩
        change b = 0 at e
        exact e.symm ▸ h
      · intro hm
        refine ⟨Finset.mem_image.mpr ⟨(v, b), hm, rfl⟩, ?_⟩
        rcases bit_cases b with e | e
        · exact e
        · exact (hB v ⟨h, e ▸ hm⟩).elim
    · simp only [a, h, ite_false, flip_zero]
      constructor
      · rintro ⟨hm, e⟩
        obtain ⟨⟨w, c⟩, hl, he⟩ := Finset.mem_image.mp hm
        change w = v at he
        subst w
        have c1 : c = 1 := (bit_cases c).resolve_left (fun hc => h (hc ▸ hl))
        change b = 1 at e
        rw [e, ← c1]
        exact hl
      · intro hm
        exact ⟨Finset.mem_image.mpr ⟨(v, b), hm, rfl⟩,
          (bit_cases b).resolve_left (fun e => h (e ▸ hm))⟩
  have hx : ∀ v ∈ U, Existential v := by
    intro v hv e
    subst v
    exact (Finset.mem_sdiff.mp hv).2 hz'
  obtain ⟨C, hc, hd⟩ := derive_blocker wf U hx a (by
    intro t ht hm
    exact agrees_block ht (block_eq.symm ▸ entails t hm))
  exact ⟨C, block_eq ▸ hc, hd⟩

end Clauses
end TreeQRes
