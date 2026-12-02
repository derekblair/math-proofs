import Mathlib

/-! Finite tournament degree averaging and the two-pool union repair. -/

namespace Sumner.HallRepair

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- No loops; between distinct vertices exactly one arc is present. -/
structure Tournament (A : V → V → Prop) : Prop where
  irrefl : ∀ x, ¬ A x x
  complete : ∀ {x y}, x ≠ y → (A x y ∨ A y x)
  asymm : ∀ {x y}, A x y → ¬ A y x

variable (A : V → V → Prop) [DecidableRel A]

def inPool (s : Finset V) (x : V) : Finset V :=
  s.filter (fun y => A y x)

def outPool (s : Finset V) (x : V) : Finset V :=
  s.filter (fun y => A x y)

private theorem degree_partition (T : Tournament A) (s : Finset V) {x : V}
    (hx : x ∈ s) :
    (inPool A s x).card + (outPool A s x).card = s.card - 1 := by
  have hu : inPool A s x ∪ outPool A s x = s.erase x := by
    ext y
    simp only [inPool, outPool, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hys, h⟩ | ⟨hys, h⟩)
      · exact ⟨fun e => T.irrefl x (e ▸ h), hys⟩
      · exact ⟨fun e => T.irrefl x (e ▸ h), hys⟩
    · rintro ⟨hne, hys⟩
      rcases T.complete hne with h | h
      · exact Or.inl ⟨hys, h⟩
      · exact Or.inr ⟨hys, h⟩
  have hd : Disjoint (inPool A s x) (outPool A s x) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hi ho
    exact T.asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp ho).2
  calc
    _ = (inPool A s x ∪ outPool A s x).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ = s.card - 1 := by rw [hu, Finset.card_erase_of_mem hx]

private theorem degree_sum_transpose (s : Finset V) :
    (∑ x ∈ s, (inPool A s x).card) =
      ∑ x ∈ s, (outPool A s x).card := by
  have count : ∀ (p : V → Prop) [DecidablePred p],
      (s.filter p).card = ∑ y ∈ s, (if p y then 1 else 0 : ℕ) := by
    intro p _
    rw [← Finset.sum_filter]
    simp
  simp only [inPool, outPool, count]
  exact Finset.sum_comm

/-- Any induced subtournament of internal indegree at most r has order at most 2r+1. -/
theorem card_le_twice_add_one (T : Tournament A) (s : Finset V) (r : ℕ)
    (h : ∀ x ∈ s, (inPool A s x).card ≤ r) :
    s.card ≤ 2 * r + 1 := by
  have hsum : (∑ x ∈ s, (inPool A s x).card) ≤ s.card * r := by
    calc
      _ ≤ ∑ _x ∈ s, r := Finset.sum_le_sum h
      _ = _ := by simp [Nat.mul_comm]
  have hidentity : 2 * (∑ x ∈ s, (inPool A s x).card) =
      s.card * (s.card - 1) := by
    calc
      _ = (∑ x ∈ s, (inPool A s x).card) +
          (∑ x ∈ s, (outPool A s x).card) := by
            rw [← degree_sum_transpose A s, two_mul]
      _ = ∑ x ∈ s, ((inPool A s x).card + (outPool A s x).card) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ _x ∈ s, (s.card - 1) := by
            exact Finset.sum_congr rfl (fun x hx => degree_partition A T s hx)
      _ = _ := by simp [Nat.mul_comm]
  by_contra! hn
  have hp : 0 < s.card := by omega
  have hh : 2 * r < s.card - 1 := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hh hp
  have hfactor : s.card * (2 * r) = 2 * (s.card * r) := by ring
  rw [hfactor] at hm
  omega

/-- Even inside a larger induced tournament, at most 2r+1 vertices
    can have internal indegree at most r. -/
theorem card_low_indegree (T : Tournament A) (s : Finset V) (r : ℕ) :
    (s.filter (fun x => (inPool A s x).card ≤ r)).card ≤ 2 * r + 1 := by
  apply card_le_twice_add_one A T _ r
  intro x hx
  have hsub : inPool A (s.filter (fun x => (inPool A s x).card ≤ r)) x ⊆
      inPool A s x := by
    intro y hy
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1, (Finset.mem_filter.mp hy).2⟩
  exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hx).2

/-- The critical Hall union. U is the complement of the fixed core vertices
    and the source hub. S is the source-hub outgoing pool before excluding
    the candidate inward hub x. X is the legal placement set for x. -/
theorem exists_large_union (T : Tournament A) (U S X : Finset V) (s : ℕ)
    (hX : X ⊆ U)
    (hFirst : s < X.card) (hSecond : 2 * s < X.card + S.card + 1) :
    ∃ x ∈ X, s ≤ (S.erase x ∪ inPool A U x).card := by
  by_cases hLarge : s < S.card
  · have hn : 0 < X.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hn
    refine ⟨x, hx, ?_⟩
    have hsub : S.erase x ⊆ S.erase x ∪ inPool A U x := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    have hc := Finset.card_le_card hsub
    by_cases hm : x ∈ S
    · rw [Finset.card_erase_of_mem hm] at hc
      omega
    · rw [Finset.erase_eq_of_notMem hm] at hc ⊢
      exact (Nat.le_of_lt hLarge).trans hc
  · by_cases hEqual : S.card = s
    · have hc : S.card < X.card := by omega
      have hex : ∃ x, x ∈ X ∧ x ∉ S :=
        Finset.exists_mem_notMem_of_card_lt_card hc
      obtain ⟨x, hx, hxs⟩ := hex
      refine ⟨x, hx, ?_⟩
      rw [← hEqual, Finset.erase_eq_of_notMem hxs]
      apply Finset.card_le_card
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    · have hSmall : S.card < s := by omega
      let Q := U \ S
      let r := s - S.card - 1
      let B := Q.filter (fun x => (inPool A Q x).card ≤ r)
      have hb : B.card ≤ 2 * r + 1 := card_low_indegree A T Q r
      have hsB : (S ∪ B).card ≤ S.card + B.card := by
        first | exact Finset.card_union_le _ _ | exact Finset.card_union_le
      have hlt : (S ∪ B).card < X.card := by
        dsimp [r] at hb
        omega
      have hex : ∃ x, x ∈ X ∧ x ∉ S ∪ B :=
        Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨x, hx, hnx⟩ := hex
      have hxs : x ∉ S := fun h => hnx (Finset.mem_union.mpr (Or.inl h))
      have hxq : x ∈ Q := Finset.mem_sdiff.mpr ⟨hX hx, hxs⟩
      have hxb : x ∉ B := fun h => hnx (Finset.mem_union.mpr (Or.inr h))
      have hi : r < (inPool A Q x).card := by
        by_contra! hh
        exact hxb (Finset.mem_filter.mpr ⟨hxq, hh⟩)
      have hd : Disjoint S (inPool A Q x) := by
        refine Finset.disjoint_left.mpr ?_
        intro y hyS hyQ
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyQ).1).2 hyS
      have hcard : (S ∪ inPool A Q x).card = S.card + (inPool A Q x).card :=
        Finset.card_union_of_disjoint hd
      have hsub : S ∪ inPool A Q x ⊆ S.erase x ∪ inPool A U x := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyS | hyQ
        · exact Finset.mem_union.mpr (Or.inl (by simpa [Finset.erase_eq_of_notMem hxs] using hyS))
        · have hp := Finset.mem_filter.mp hyQ
          exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp.1).1, hp.2⟩))
      have hcu := Finset.card_le_card hsub
      dsimp [r] at hi
      exact ⟨x, hx, by omega⟩

/-- The two-pool instance of Hall, expressed as disjoint prescribed-size selections. -/
theorem exists_disjoint_bundles (P Q : Finset V) (a b : ℕ)
    (ha : a ≤ P.card) (hb : b ≤ Q.card) (hab : a + b ≤ (P ∪ Q).card) :
    ∃ P' Q' : Finset V, P' ⊆ P ∧ Q' ⊆ Q ∧ P'.card = a ∧
      Q'.card = b ∧ Disjoint P' Q' := by
  let D := P \ Q
  have hD : D ⊆ P := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hun : D.card + Q.card = (P ∪ Q).card :=
    Finset.card_sdiff_add_card P Q
  by_cases hbig : a ≤ D.card
  · obtain ⟨P', hP', hPc⟩ := Finset.exists_subset_card_eq hbig
    obtain ⟨Q', hQ', hQc⟩ := Finset.exists_subset_card_eq hb
    refine ⟨P', Q', hP'.trans hD, hQ', hPc, hQc, Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hP' hx)).2 (hQ' hy)
  · obtain ⟨P', hDP, hPP, hPc⟩ :=
      Finset.exists_subsuperset_card_eq hD (by omega : D.card ≤ a) ha
    have hdP : P' \ Q = D := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨hPP (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨hDP hx, (Finset.mem_sdiff.mp hx).2⟩
    have hcount : (Q \ P').card + a = D.card + Q.card := by
      calc
        _ = (Q ∪ P').card := by rw [← hPc]; exact Finset.card_sdiff_add_card Q P'
        _ = (P' ∪ Q).card := by rw [Finset.union_comm]
        _ = _ := by rw [← hdP]; exact (Finset.card_sdiff_add_card P' Q).symm
    have hsub : b ≤ (Q \ P').card := by omega
    obtain ⟨Q', hQ', hQc⟩ := Finset.exists_subset_card_eq hsub
    refine ⟨P', Q', hPP, ?_, hPc, hQc, Finset.disjoint_left.mpr ?_⟩
    · intro x hx
      exact (Finset.mem_sdiff.mp (hQ' hx)).1
    · intro x hx hy
      exact (Finset.mem_sdiff.mp (hQ' hy)).2 hx

/-- Two opposite-signed hubs can be finished once both individual bounds
    hold for all legal inward placements and the aggregate size bounds hold. -/
theorem exists_two_hub_selection (T : Tournament A) (U S X : Finset V)
    (a b : ℕ) (hX : X ⊆ U)
    (hFirst : a + b < X.card) (hSecond : 2 * (a + b) < X.card + S.card + 1)
    (hOut : ∀ x ∈ X, a ≤ (S.erase x).card)
    (hIn : ∀ x ∈ X, b ≤ (inPool A U x).card) :
    ∃ x ∈ X, ∃ P Q : Finset V, P ⊆ S.erase x ∧ Q ⊆ inPool A U x ∧
      P.card = a ∧ Q.card = b ∧ Disjoint P Q := by
  obtain ⟨x, hx, hu⟩ := exists_large_union A T U S X (a + b) hX hFirst hSecond
  obtain ⟨P, Q, hP, hQ, hPc, hQc, hd⟩ :=
    exists_disjoint_bundles (S.erase x) (inPool A U x) a b (hOut x hx) (hIn x hx) hu
  exact ⟨x, hx, P, Q, hP, hQ, hPc, hQc, hd⟩

#print axioms Sumner.HallRepair.card_le_twice_add_one
#print axioms Sumner.HallRepair.card_low_indegree
#print axioms Sumner.HallRepair.exists_large_union
#print axioms Sumner.HallRepair.exists_disjoint_bundles
#print axioms Sumner.HallRepair.exists_two_hub_selection

end Sumner.HallRepair
