import MathProofs.C10StrongClique.Six.OrderBounds

/-! At caps six and seven, a putative violation with matching number at most
five must have a cover of order five. -/

namespace C10Profile.Six
open Finset SimpleGraph

variable {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem four (e : Example G H Δ) (C : Finset V) (n : C.card ≤ 9)
    (rich : 5*Δ-7 ≤ edges H C) : edges H C ≤ 3*Δ+7 ∧
    ∀ x ∉ C, edges H C + H.degree x ≤ 6*Δ-8 := by
  have caps := e.caps
  have b := cut_limit G e.cap C
  have up := Nat.mul_le_mul_right Δ n
  have l := lower e C
  have top : edges H C ≤ 3*Δ+7 := by
    by_contra! bad
    have q := all_meet e C (by omega) (.inr ⟨n,by omega⟩)
    omega
  refine ⟨top,?_⟩
  intro x hx
  have t : edges H C + num G C x ≤ 6*Δ-10 := by
    by_cases eq : C.card = 9
    · have size : (insert x C).card = 10 := by rw [card_insert_of_notMem hx,eq]
      have a := add H C x hx
      have h := ten_bound e _ size (by omega)
      rw [add G C x hx] at h
      omega
    have h := single_le_sum (f := num G C) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hx)
    have up8 := Nat.mul_le_mul_right Δ (show C.card ≤ 8 by omega)
    omega
  by_contra! bad
  have u := split H C x
  have sub : num H C x ≤ num G C x := card_le_card (inter_subset_inter
    (fun _ h => (G.mem_neighborFinset _ _).mpr (e.sub ((H.mem_neighborFinset _ _).mp h))) Subset.rfl)
  have m := load e C hx (.inr ⟨n,by omega⟩)
  have d := Nat.mul_le_mul_right (Δ-1 - num G C x) (show 3 ≤ num H Cᶜ x by omega)
  omega

private theorem rich_piece (e : Example G H Δ) (S : Finset V) (pos : 0 < S.card/2)
    (le : S.card/2 ≤ 5) (rich : Δ*(S.card/2) ≤ edges H S + (7-Δ)) :
    S.card/2 = 4 := by
  have caps := e.caps
  have c := choose_bound H S
  have a : 8 ≤ S.card := by
    by_contra! h
    have z := seven_set e S (by omega)
    interval_cases S.card <;> norm_num [Nat.choose] at c rich <;> omega
  have b : S.card ≤ 9 := by
    by_contra! h
    rw [show S.card / 2 = 5 by omega] at rich
    rcases (show S.card = 10 ∨ S.card = 11 by omega) with t|t
    · have := lower e S
      have := ten_bound e S t (by omega)
      omega
    · have := eleven_bound e S t
      omega
  omega

theorem cover (e : Example G H Δ) (small : SmallMatching H 5) : Cover H 5 := by
  classical
  have caps := e.caps
  obtain ⟨R,I,_,F,budget,dis,pieces⟩ := Barrier.decomposition H small
  let j (i : I) := (F i).card/2
  let E (i : I) := edges H (F i)
  change R.card + ∑ i, j i ≤ 5 at budget
  have count : H.edgeFinset.card ≤ R.card * Δ + ∑ i, E i := Barrier.sum_bound R F e.bound pieces
  rw [e.count] at count
  have total : 6*Δ-7 ≤ (if Δ = 6 then R.card * 6 else R.card * 7) + ∑ i, E i := by
    rcases caps with h|h <;> rw [h] at count ⊢ <;> simpa using count
  clear count
  have loose : 6*Δ-7 ≤ R.card * 7 + ∑ i, E i := by split_ifs at total <;> omega
  have cl (i) : E i ≤ (F i).card.choose 2 := choose_bound H _
  have nil (i) (h : j i = 0) : E i = 0 := by
    have t := cl i
    rw [Nat.choose_eq_zero_of_lt (show (F i).card < 2 by unfold j at h; omega)] at t
    omega
  by_cases empty : ∀ i, j i = 0
  · have z : ∑ i, E i = 0 := sum_eq_zero fun i _ => nil _ (empty i)
    refine ⟨R,by omega,?_⟩
    intro x y h
    rcases pieces h with a|b|⟨i,a,b⟩
    · exact .inl a
    · exact .inr b
    have := empty i
    unfold j at this
    exact (h.ne (card_le_one.mp (show (F i).card ≤ 1 by omega) x a y b)).elim
  push Not at empty
  obtain ⟨i,pos,rich⟩ : ∃ i, 0 < j i ∧ Δ*j i ≤ E i + (7-Δ) := by
    by_contra! bad
    obtain ⟨w,hw⟩ := empty
    have lt := bad w (by omega)
    have le : ∑ i ∈ univ.erase w, E i ≤ ∑ i ∈ univ.erase w, Δ * j i := by
      apply sum_le_sum
      intro i _
      by_cases h : j i = 0
      · simp [nil i h]
      have := bad i (by omega)
      omega
    rw [← mul_sum] at le
    have a := add_sum_erase univ E (mem_univ w)
    have b := add_sum_erase univ j (mem_univ w)
    rcases caps with h|h <;> rw [h] at le lt total <;> norm_num at total <;> omega
  have a := add_sum_erase univ E (mem_univ i)
  have b := add_sum_erase univ j (mem_univ i)
  have hi : j i ≤ 5 := by omega
  have eq : j i = 4 := rich_piece e _ pos hi rich
  have l : (F i).card ≤ 9 := by unfold j at eq; omega
  rw [eq] at rich
  have q : 5*Δ-7 ≤ edges H (F i) := show 5*Δ-7 ≤ E i by omega
  obtain ⟨z,more⟩ := four e (F i) l q
  change E i ≤ 3*Δ+7 at z
  have tiny (t) (ht : t ∈ univ.erase i) : j t ≤ ∑ t ∈ univ.erase i, j t :=
    single_le_sum (f := j) (fun _ _ => Nat.zero_le _) ht
  have le : ∑ t ∈ univ.erase i, E t ≤ ∑ t ∈ univ.erase i, 3 * j t := by
    apply sum_le_sum
    intro t ht
    have h := tiny t ht
    have m : j t ≤ 1 := by omega
    have d := cl t
    unfold j at m ⊢
    have u : (F t).card ≤ 3 := by omega
    interval_cases (F t).card <;> norm_num [Nat.choose] at d ⊢ <;> omega
  rw [← mul_sum] at le
  obtain ⟨x,hx⟩ := card_eq_one.mp (show R.card = 1 by omega)
  have xR : x ∈ R := by rw [hx]; simp
  have nx := disjoint_left.mp (dis i) xR
  have ed ⦃v w⦄ (vw : H.Adj v w) : v ∈ ({x} : Finset V) ∨ w ∈ ({x} : Finset V) ∨
      ∃ _ : Unit, v ∈ F i ∧ w ∈ F i := by
    rw [← hx]
    rcases pieces vw with s|t|⟨k,g,h⟩
    · exact .inl s
    · exact .inr (.inl t)
    by_cases r : k = i
    · subst k; exact .inr (.inr ⟨(),g,h⟩)
    have k0 := tiny k (mem_erase.mpr ⟨r,mem_univ _⟩)
    have m : j k = 0 := by omega
    unfold j at m
    exact (vw.ne (card_le_one.mp (show (F k).card ≤ 1 by omega) v g w h)).elim
  have limit : H.edgeFinset ⊆ H.incidenceFinset x ∪
      (H.induce (F i : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
    intro a
    induction a using Sym2.inductionOn with
    | _ v w =>
      intro ha
      have vw := H.mem_edgeSet.mp (mem_edgeFinset.mp ha)
      rcases ed vw with s|s|⟨_,g,h⟩
      · obtain rfl := mem_singleton.mp s
        exact mem_union_left _ (mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_left_iff.mpr vw))
      · obtain rfl := mem_singleton.mp s
        exact mem_union_left _ (mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_right_iff.mpr vw))
      · exact mem_union_right _ (mem_image.mpr ⟨s((⟨v,g⟩ : F i),(⟨w,h⟩ : F i)),
          mem_edgeFinset.mpr ((H.induce (F i : Set V)).mem_edgeSet.mpr vw),rfl⟩)
  have upper : H.edgeFinset.card ≤ (H.incidenceFinset x).card + edges H (F i) :=
    (card_le_card limit).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  rw [card_incidenceFinset_eq_degree,e.count] at upper
  have := more x nx
  omega

end C10Profile.Six
