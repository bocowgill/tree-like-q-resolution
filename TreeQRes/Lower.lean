module

public import TreeQRes.SliceCard

@[expose] public noncomputable section

namespace TreeQRes

open Finset Problem

/-- Propositional steps join forests without introducing reduction nodes. -/
inductive Forest (E : Type) where
  | empty
  | join (left right : Forest E)
  | reduction (test : Finset (E × Bit)) (value : Bit) (children : Forest E)

namespace Forest

variable {E L V : Type} [AddCommGroup V] [Module Bit V]
variable (P : Problem E L V)

def count : Forest E → ℕ
  | .empty => 0
  | .join a b => a.count + b.count
  | .reduction _ _ a => a.count + 1

def hits (x : V) : Forest E → Prop
  | .empty => False
  | .join a b => hits x a ∨ hits x b
  | .reduction T _ _ => P.tests T x

def Valid : Forest E → Prop
  | .empty => True
  | .join a b => Valid a ∧ Valid b
  | .reduction T z children =>
      (∀ x, P.tests T x → P.response x ≠ z → children.hits P x) ∧ Valid children

end Forest

section Extract
variable {E L V : Type} [DecidableEq E] [DecidableEq L]
variable [AddCommGroup V] [Module Bit V]

def cutTest (C : Clause E L) : Finset (E × Bit) :=
  C.biUnion (fun l => match l.1 with
    | .early i => {(i, flip l.2)}
    | _ => ∅)

omit [DecidableEq L] in
lemma mem_cutTest {C : Clause E L} {i : E} {b : Bit} :
    (i,b) ∈ cutTest C ↔ (.early i, flip b) ∈ C := by
  rw [cutTest, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v,c⟩, hm, hl⟩
    cases v with
    | early j =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hl
        obtain ⟨rfl,h⟩ := hl
        simpa [h] using hm
    | z => simp at hl
    | late _ => simp at hl
  · intro h
    exact ⟨_, h, by simp⟩

omit [DecidableEq L] in
lemma cutTest_iff (P : Problem E L V) {C : Clause E L} (early : IsEarly C)
    (x : V) (b : Bit) (t : L → Bit) :
    P.tests (cutTest C) x ↔ ¬ TrueClause C (assignment (P.early x) b t) := by
  constructor
  · intro ht
    rintro ⟨⟨v,a⟩, hm, hv⟩
    obtain ⟨i,e⟩ := early (v,a) hm
    change v = .early i at e
    subst v
    have hh := ht (i, flip a) (mem_cutTest.mpr (by simpa using hm))
    change P.early x i = a at hv
    exact flip_ne a (hh.symm.trans hv)
  · intro ht l hl
    obtain ⟨i,a⟩ := l
    by_contra ne
    exact ht ⟨(.early i, flip a), mem_cutTest.mp hl, eq_flip_of_ne ne⟩

/-- Extract the forest at the first-reduction boundary of a proof, and
propagate propositional truth in the part above the boundary. -/
lemma Proof.cut_forest (P : Problem E L V) (proj : P.Projection) {C : Clause E L} {k : ℕ}
    (t : Proof P.matrix C k) :
    ∃ F : Forest E, F.count = k ∧ F.Valid P ∧
      ∀ (x : V) (b : Bit) (late : L → Bit),
        TrueMatrix P.matrix (assignment (P.early x) b late) →
        ¬ F.hits P x → TrueClause C (assignment (P.early x) b late) := by
  classical
  induction t with
  | ax hm _ => exact ⟨.empty, rfl, trivial, fun _ _ _ ht _ => ht _ hm⟩
  | res _ _ _ _ _ _ ih1 ih2 =>
      obtain ⟨A,ha,va,sa⟩ := ih1
      obtain ⟨B,hb,vb,sb⟩ := ih2
      refine ⟨.join A B, by simp [Forest.count,ha,hb], ⟨va,vb⟩, ?_⟩
      intro x b late ht nothit
      exact eval_resolution (sa x b late ht fun e => nothit (.inl e))
        (sb x b late ht fun e => nothit (.inr e))
  | @ur C b n early _ ih =>
      obtain ⟨F,hf,vf,sf⟩ := ih
      refine ⟨.reduction (cutTest C) (flip b) F, by simp [Forest.count,hf], ⟨?_,vf⟩, ?_⟩
      · intro x hx hwrong
        by_contra nhit
        obtain ⟨t,ht⟩ := (proj _ _).mpr ⟨x,rfl,Ne.symm hwrong⟩
        obtain ⟨l,hl,hval⟩ := sf x (flip b) t ht nhit
        rcases Finset.mem_insert.mp hl with rfl | h
        · exact flip_ne b hval
        · exact (cutTest_iff P early x (flip b) t).mp hx ⟨l,h,hval⟩
      · intro x b late _ nhit
        exact not_not.mp (fun h => nhit ((cutTest_iff P early x b late).mpr h))

end Extract

namespace Forest

variable {E L V : Type} [DecidableEq E] [AddCommGroup V] [Module Bit V] [Fintype V]
variable (P : Problem E L V)

def flat (U : Finset (E × Bit)) : Forest E → Prop
  | .empty => True
  | .join A B => flat U A ∧ flat U B
  | .reduction T _ _ => P.mono (U ∪ T)

def support (H : Finset V) (F : Forest E) : Finset V :=
  open Classical in H.filter (fun x => F.hits P x)

omit [DecidableEq E] [Fintype V] in
@[simp] lemma mem_support {H : Finset V} {F : Forest E} {x : V} :
    x ∈ F.support P H ↔ x ∈ H ∧ F.hits P x := by classical simp [support]

omit [DecidableEq E] [Fintype V] in
@[simp] lemma empty_support (H : Finset V) : (Forest.empty : Forest E).support P H = ∅ := by
  classical
  ext x
  simp [hits]

omit [DecidableEq E] [Fintype V] in
lemma support_join (H : Finset V) (A B : Forest E) :
    open Classical in
    (Forest.join A B).support P H = A.support P H ∪ B.support P H := by
  classical
  ext x
  simp [hits, and_or_left]

lemma support_node (U T : Finset (E × Bit)) (z : Bit) (F : Forest E) :
    (Forest.reduction T z F).support P (P.slice U) = P.slice (U ∪ T) := by
  classical
  ext x
  simp [hits, P.slice_union]

lemma support_side_node (U T : Finset (E × Bit)) (z b : Bit) (F : Forest E) :
    (Forest.reduction T z F).support P (P.side (P.slice U) b) =
      P.side (P.slice (U ∪ T)) b := by
  classical
  ext x
  simp [hits, P.slice_union, and_assoc, and_comm]

lemma flat_card {cap : ℕ} (terminal : ∀ T, P.mono T → (P.slice T).card ≤ cap)
    (U : Finset (E × Bit)) (F : Forest E) (fl : F.flat P U) :
    (F.support P (P.slice U)).card ≤ cap * F.count := by
  classical
  induction F with
  | empty => simp [count]
  | join A B ihA ihB =>
      rw [support_join, count, Nat.mul_add]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ihA fl.1) (ihB fl.2))
  | reduction T z F _ =>
      rw [support_node]
      have h := terminal (U ∪ T) fl
      simp only [count, Nat.mul_succ]
      omega

/-- On a mixed slice the two color classes have equal cardinality. At a
reduction, the children cover the wrong color. Charge any mixed first
reduction to its children, which saves at least one occurrence. -/
lemma color_card {cap : ℕ} (positive : 0 < cap)
    (terminal : ∀ T, P.mono T → (P.slice T).card ≤ cap)
    (U : Finset (E × Bit)) (F : Forest E) (well : F.Valid P) (b : Bit) :
    (F.support P (P.side (P.slice U) b)).card ≤ cap * F.count ∧
    (¬ F.flat P U → (F.support P (P.side (P.slice U) b)).card < cap * F.count) := by
  classical
  induction F generalizing U b with
  | empty => simp [count, flat]
  | join A B ihA ihB =>
      obtain ⟨a, strictA⟩ := ihA U well.1 b
      obtain ⟨d, strictB⟩ := ihB U well.2 b
      rw [support_join, count, Nat.mul_add]
      have bound := Finset.card_union_le (A.support P (P.side (P.slice U) b))
        (B.support P (P.side (P.slice U) b))
      refine ⟨bound.trans (Nat.add_le_add a d), ?_⟩
      intro nf
      by_cases fa : A.flat P U
      · exact bound.trans_lt (Nat.add_lt_add_of_le_of_lt a (strictB fun fb => nf ⟨fa,fb⟩))
      · exact bound.trans_lt (Nat.add_lt_add_of_lt_of_le (strictA fa) d)
  | reduction T z F ih =>
      rw [support_side_node]
      by_cases cm : P.mono (U ∪ T)
      · have sub : P.side (P.slice (U ∪ T)) b ⊆ P.slice (U ∪ T) :=
          fun _ hx => (P.mem_side.mp hx).1
        have h := (Finset.card_le_card sub).trans (terminal _ cm)
        refine ⟨?_,fun nf => (nf cm).elim⟩
        simp only [count, Nat.mul_succ]
        omega
      · have sub : P.side (P.slice (U ∪ T)) (flip z) ⊆
            F.support P (P.side (P.slice (U ∪ T)) (flip z)) := by
          intro x hm
          obtain ⟨hx, hb⟩ := P.mem_side.mp hm
          rw [P.slice_union] at hx
          exact (mem_support P).mpr ⟨hm, well.1 x (P.mem_slice.mp (Finset.mem_inter.mp hx).2)
            (fun h => flip_ne z (hb.symm.trans h))⟩
        have bound := (Finset.card_le_card sub).trans (ih (U ∪ T) well.2 (flip z)).1
        have cp : (P.side (P.slice (U ∪ T)) b).card ≤ cap * F.count := by
          by_cases eq : b = z
          · rwa [eq, P.side_balanced cm z]
          · rwa [eq_flip_of_ne eq]
        simp only [count, Nat.mul_succ]
        exact ⟨by omega, fun _ => by omega⟩

end Forest

namespace Problem
variable {E L V : Type} [DecidableEq E] [DecidableEq L]
variable [AddCommGroup V] [Module Bit V] [Fintype V] (P : Problem E L V)

theorem lower {S : Finset E} (short : P.Shortest S) (nz : P.target ≠ 0)
    (proj : P.Projection) {k : ℕ} (proof : Proof P.matrix ∅ k) :
    2 ^ (S.card - 1) + 1 ≤ k := by
  classical
  obtain ⟨F, rfl, valid, reach⟩ := proof.cut_forest P proj
  have cover (x : V) : F.hits P x := by
    by_contra nh
    obtain ⟨t, ht⟩ := (proj _ _).mpr ⟨x,rfl,flip_ne (P.response x)⟩
    obtain ⟨l,hl,_⟩ := reach x (flip (P.response x)) t ht nh
    exact Finset.notMem_empty l hl
  have all (H : Finset V) : F.support P H = H := by
    ext x
    simp [cover]
  let d := Module.finrank Bit V
  let cap := 2 ^ (d - S.card)
  have positive : 0 < cap := by dsimp [cap]; positivity
  have nonzero : 0 < S.card := by
    by_contra! h
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact nz (by simpa [he] using short.1.symm)
  have hdim : S.card ≤ d := P.word_card_le_dim short
  have prod : cap * 2 ^ (S.card - 1) = 2 ^ (d - 1) := by
    change 2 ^ (d - S.card) * 2 ^ (S.card - 1) = 2 ^ (d - 1)
    rw [← pow_add]
    congr 1
    omega
  have big : cap * (2 * 2 ^ (S.card - 1)) = 2 ^ d := by
    rw [Nat.mul_left_comm, prod, Nat.mul_comm 2, ← pow_succ]
    congr 1
    omega
  by_cases fl : F.flat P ∅
  · have h := F.flat_card P (fun _ hm => P.mono_card short hm) ∅ fl
    rw [all, P.slice_empty, Finset.card_univ, card_binary] at h
    change 2 ^ d ≤ cap * F.count at h
    rw [← big] at h
    have e := Nat.le_of_mul_le_mul_left h positive
    have value : 0 < 2 ^ (S.card - 1) := by positivity
    omega
  · have h := (F.color_card P positive (fun _ hm => P.mono_card short hm) ∅ valid 0).2 fl
    rw [all, P.slice_empty, P.whole_side_card nz] at h
    change 2 ^ (d - 1) < cap * F.count at h
    rw [← prod] at h
    exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h)

end Problem
end TreeQRes
