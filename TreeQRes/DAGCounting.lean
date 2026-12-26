module

public import TreeQRes.DAGCuts

@[expose] public noncomputable section

namespace TreeQRes

open Finset

namespace Forest

def joinList {E I : Type} (f : I → Forest E) : List I → Forest E
  | [] => .empty
  | i :: is => .join (f i) (joinList f is)

theorem count_joinList {E I : Type} (f : I → Forest E) (s : List I) :
    (joinList f s).count = (s.map fun i => (f i).count).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [joinList, count, ih]

variable {E L V I : Type} [AddCommGroup V] [Module Bit V] (P : Problem E L V)

theorem hits_joinList (f : I → Forest E) (s : List I) (x : V) :
    (joinList f s).hits P x ↔ ∃ i ∈ s, (f i).hits P x := by
  induction s with
  | nil => simp [joinList,hits]
  | cons i s ih => simp [joinList,hits,ih]

theorem valid_joinList (f : I → Forest E) (s : List I) :
    (joinList f s).Valid P ↔ ∀ i ∈ s, (f i).Valid P := by
  induction s with
  | nil => simp [joinList,Valid]
  | cons i s ih => simp [joinList,Valid,ih]

end Forest

namespace DAG

variable {E L : Type} {n : ℕ} (G : DAG E L n)

theorem histories_head {fuel : ℕ} {i : Fin n} {p : List (Fin n)}
    (hp : p ∈ G.historiesFrom fuel i) : p.head? = some i := by
  cases fuel with
  | zero => simp [historiesFrom] at hp
  | succ fuel =>
    rw [historiesFrom, mem_insert] at hp
    rcases hp with rfl | hp
    · rfl
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
      obtain ⟨q,_,hq⟩ := mem_map.mp hj
      rw [← hq]
      rfl

/-- A finite history records precisely the consecutive first-reduction
cuts. The recursion budget bounds the list length. -/
theorem mem_historiesFrom_iff (fuel : ℕ) (i : Fin n) (p : List (Fin n)) :
    p ∈ G.historiesFrom fuel i ↔
      p.head? = some i ∧ p.IsChain (fun a b => b ∈ G.children a) ∧ p.length ≤ fuel := by
  induction fuel generalizing i p with
  | zero =>
    constructor
    · simp [historiesFrom]
    · rintro ⟨hh,_,hl⟩
      cases p <;> simp_all
  | succ fuel ih =>
    constructor
    · intro hp
      have head := G.histories_head hp
      rw [historiesFrom,mem_insert] at hp
      rcases hp with rfl | hp
      · simp
      · obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hp
        obtain ⟨q,hq,he⟩ := mem_map.mp hm
        change i :: q = p at he
        subst p
        obtain ⟨hh,hc,hl⟩ := (ih j q).mp hq
        cases q with
        | nil => simp at hh
        | cons a q =>
          have e : a = j := Option.some.inj hh
          subst a
          exact ⟨head,List.isChain_cons_cons.mpr ⟨hj,hc⟩,Nat.succ_le_succ hl⟩
    · rintro ⟨hh,hc,hl⟩
      cases p with
      | nil => simp at hh
      | cons a q =>
        have e : a = i := Option.some.inj hh
        subst a
        rw [historiesFrom,mem_insert]
        cases q with
        | nil => exact Or.inl rfl
        | cons j q =>
          obtain ⟨hj,hc⟩ := List.isChain_cons_cons.mp hc
          refine Or.inr (mem_biUnion.mpr ⟨j,hj,mem_map.mpr ⟨j :: q,?_,rfl⟩⟩)
          exact (ih j (j :: q)).mpr ⟨rfl,hc,Nat.le_of_succ_le_succ hl⟩

private theorem length_of_chain (p : List (Fin n)) (i : Fin n) (hh : p.head? = some i)
    (hc : p.IsChain (fun a b => b ∈ G.children a)) :
    p.length ≤ i.val + 1 := by
  induction p generalizing i with
  | nil => simp at hh
  | cons j p ih =>
    have he : j = i := Option.some.inj hh
    subst j
    cases p with
    | nil => simp
    | cons j p =>
      obtain ⟨hj,hc⟩ := List.isChain_cons_cons.mp hc
      have hl := ih j rfl hc
      have ht := (G.children_mem hj).2
      simp only [List.length_cons] at hl ⊢
      omega

/-- All backward reduction histories appear in the counted set. Strict
backward references provide the length bound and exclude any fuel effect. -/
theorem mem_reductionSequences_iff (sink : Fin n) (p : List (Fin n)) :
    p ∈ G.reductionSequences sink ↔
      (∃ i ∈ G.frontier sink, p.head? = some i) ∧
      p.IsChain (fun a b => b ∈ G.children a) := by
  rw [reductionSequences,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hp⟩
    have hh := (G.mem_historiesFrom_iff n i p).mp hp
    exact ⟨⟨i,hi,hh.1⟩,hh.2.1⟩
  · rintro ⟨⟨i,hi,hh⟩,hc⟩
    refine ⟨i,hi,(G.mem_historiesFrom_iff n i p).mpr ⟨hh,hc,?_⟩⟩
    exact (G.length_of_chain p i hh hc).trans i.isLt

theorem histories_disjoint (s : Finset (Fin n)) (fuel : ℕ) :
    (s : Set (Fin n)).PairwiseDisjoint (G.historiesFrom fuel) := by
  intro i _ j _ hne
  rw [Function.onFun, disjoint_left]
  intro p hi hj
  exact hne (Option.some.inj ((G.histories_head hi).symm.trans (G.histories_head hj)))

theorem histories_card_succ (fuel : ℕ) (i : Fin n) :
    (G.historiesFrom (fuel+1) i).card =
      (∑ j ∈ G.children i, (G.historiesFrom fuel j).card) + 1 := by
  let s := G.children i
  let f (j : Fin n) := (G.historiesFrom fuel j).map
    (⟨List.cons i,List.cons_injective⟩ : List (Fin n) ↪ List (Fin n))
  have hm : [i] ∉ s.biUnion f := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,he⟩ := mem_map.mp hj
    change i :: p = [i] at he
    have hz : p = [] := (List.cons.inj he).2
    have hh := G.histories_head hp
    simp [hz] at hh
  have hd : (s : Set (Fin n)).PairwiseDisjoint f := by
    intro a _ b _ hne
    rw [Function.onFun,disjoint_left]
    intro p ha hb
    obtain ⟨q,hqa,heq⟩ := mem_map.mp ha
    obtain ⟨r,hrb,her⟩ := mem_map.mp hb
    have he : q = r := List.cons_injective (heq.trans her.symm)
    exact hne (Option.some.inj ((G.histories_head hqa).symm.trans (he ▸ G.histories_head hrb)))
  rw [historiesFrom]
  change (insert [i] (s.biUnion f)).card = _
  rw [card_insert_of_notMem hm, card_biUnion hd]
  simp only [f,card_map,s]

variable [DecidableEq E]

def unfoldFrom : ℕ → Fin n → Forest E
  | 0, _ => .empty
  | fuel + 1, i =>
      .reduction (cutTest (G.clause i)) (G.value i)
        (Forest.joinList (unfoldFrom fuel) (G.children i).toList)

theorem unfold_count (fuel : ℕ) (i : Fin n) :
    (G.unfoldFrom fuel i).count = (G.historiesFrom fuel i).card := by
  induction fuel generalizing i with
  | zero => simp [unfoldFrom,Forest.count,historiesFrom]
  | succ fuel ih =>
    rw [unfoldFrom, Forest.count, Forest.count_joinList, sum_map_toList, G.histories_card_succ]
    simp only [ih]

variable [DecidableEq L] {V : Type} [AddCommGroup V] [Module Bit V]

omit [DecidableEq L] in
theorem unfold_hits (P : Problem E L V) {fuel : ℕ} {i : Fin n}
    (hi : i.val < fuel) (x : V) :
    (G.unfoldFrom fuel i).hits P x ↔ P.tests (cutTest (G.clause i)) x := by
  cases fuel with
  | zero => omega
  | succ k => rfl

theorem unfold_valid (P : Problem E L V) (proj : P.Projection) (wf : G.Valid P.matrix)
    (fuel : ℕ) (i : Fin n) (hi : i.val < fuel) (hr : G.isReduction i = true) :
    (G.unfoldFrom fuel i).Valid P := by
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
    rw [unfoldFrom,Forest.Valid]
    refine ⟨?_,?_⟩
    · intro x hx hw
      obtain ⟨j,hj,ht⟩ := G.children_cover P proj wf hr x hx hw
      have hl : j.val < k := by have := (G.children_mem hj).2; omega
      exact (Forest.hits_joinList P _ _ _).mpr
        ⟨j,mem_toList.mpr hj,(G.unfold_hits P hl x).mpr ht⟩
    · apply (Forest.valid_joinList P _ _).mpr
      intro j hj
      have hh := G.children_mem (mem_toList.mp hj)
      exact ih j (by omega) hh.1

theorem finite_forest (P : Problem E L V) (proj : P.Projection) (wf : G.Valid P.matrix)
    (sink : Fin n) (empty : G.clause sink = ∅) :
    ∃ F : Forest E, F.count = (G.reductionSequences sink).card ∧
      F.Valid P ∧ ∀ x, F.hits P x := by
  let F := Forest.joinList (G.unfoldFrom n) (G.frontier sink).toList
  refine ⟨F,?_,?_,?_⟩
  · rw [reductionSequences, card_biUnion (G.histories_disjoint _ _)]
    simp only [F,Forest.count_joinList, sum_map_toList, G.unfold_count]
  · exact (Forest.valid_joinList P _ _).mpr fun i hi =>
      G.unfold_valid P proj wf n i i.isLt (G.frontier_mem _ _ (mem_toList.mp hi)).1
  · intro x
    obtain ⟨j,hj,hx⟩ := G.sink_cover P proj wf sink empty x
    exact (Forest.hits_joinList P _ _ _).mpr
      ⟨j,mem_toList.mpr hj,(G.unfold_hits P j.isLt x).mpr hx⟩

end DAG

/-- The tree occurrence bound applies to the distinct sequences of
universal reductions in an arbitrary ordinary Q-resolution DAG. -/
theorem dag_reduction_sequence_bound {E L V : Type} {n : ℕ}
    [DecidableEq E] [DecidableEq L] [Fintype E] [Fintype L]
    [AddCommGroup V] [Module Bit V] [Fintype V]
    (P : Problem E L V) (S : Finset E) (short : P.Shortest S)
    (nonzero : P.target ≠ 0) (projection : P.Projection)
    (G : DAG E L n) (wf : G.Valid P.matrix) (sink : Fin n) (empty : G.clause sink = ∅) :
    2 ^ (S.card - 1) + 1 ≤ (G.reductionSequences sink).card := by
  classical
  obtain ⟨F, he, valid, cover⟩ := G.finite_forest P projection wf sink empty
  rw [← he]
  have all (H : Finset V) : F.support P H = H := by
    ext x
    simp [cover]
  let d := Module.finrank Bit V
  let cap := 2 ^ (d - S.card)
  have positive : 0 < cap := by dsimp [cap]; positivity
  have nonempty : 0 < S.card := by
    by_contra! h
    have hs : S = ∅ := card_eq_zero.mp (by omega)
    exact nonzero (by simpa [hs] using short.1.symm)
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
    rw [all, P.slice_empty, card_univ, card_binary] at h
    change 2 ^ d ≤ cap * F.count at h
    rw [← big] at h
    have e := Nat.le_of_mul_le_mul_left h positive
    have value : 0 < 2 ^ (S.card - 1) := by positivity
    omega
  · have h := (F.color_card P positive (fun _ hm => P.mono_card short hm) ∅ valid 0).2 fl
    rw [all, P.slice_empty, P.whole_side_card nonzero] at h
    change 2 ^ (d - 1) < cap * F.count at h
    rw [← prod] at h
    exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h)

end TreeQRes
