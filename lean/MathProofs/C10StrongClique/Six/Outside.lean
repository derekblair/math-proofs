import MathProofs.C10StrongClique.Six.Counts

/-! An exterior selected edge gives a cover of the piece. The cover
vertices lose a degree slot, and the other vertices can see only the
cover. The second restriction is useful even for pieces of order seven. -/

namespace C10Profile.Six
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

structure Example (G H : SimpleGraph V) (Δ : ℕ) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop where
  caps : Δ = 6 ∨ Δ = 7
  sub : H ≤ G
  strong : StrongEdges G H
  free : Free G
  cap : ∀ x, G.degree x ≤ Δ
  count : H.edgeFinset.card = 6*Δ-7

variable {Δ : ℕ}

omit [DecidableEq V] in
theorem Example.bound (e : Example G H Δ) (x : V) : H.degree x ≤ Δ :=
  (H.degree_le_of_le e.sub).trans (e.cap x)

section
variable (e : Example G H Δ)
include e

omit [DecidableEq V] in
theorem lower (S : Finset V) : edges H S ≤ edges G S :=
  card_le_card (edgeFinset_mono (show H.induce (S : Set V) ≤ G.induce (S : Set V)
    from fun _ _ h => e.sub h))

theorem contact (S : Finset V) {x y : V} (hx : x ∉ S) (hy : y ∉ S) (xy : H.Adj x y) :
    ∃ a ≤ num G S x + num G S y, a ≤ S.card ∧
      2 * edges H S ≤ a*(Δ-1) + (S.card-a)*a := by
  let A := (G.neighborFinset x ∩ S) ∪ (G.neighborFinset y ∩ S)
  have inc : A ⊆ S := union_subset inter_subset_right inter_subset_right
  have low (z) (hz : z ∈ A) : num H S z ≤ Δ-1 := by
    obtain ⟨v,hv,adj⟩ : ∃ v ∉ S, G.Adj v z := by
      rcases mem_union.mp hz with a|b
      · exact ⟨x,hx,(G.mem_neighborFinset _ _).mp (mem_inter.mp a).1⟩
      · exact ⟨y,hy,(G.mem_neighborFinset _ _).mp (mem_inter.mp b).1⟩
    have le : insert v (H.neighborFinset z ∩ S) ⊆ G.neighborFinset z := by
      apply insert_subset_iff.mpr
      exact ⟨(G.mem_neighborFinset _ _).mpr adj.symm,fun w h =>
        (G.mem_neighborFinset _ _).mpr (e.sub ((H.mem_neighborFinset _ _).mp (mem_inter.mp h).1))⟩
    have l := (card_le_card le).trans ((G.card_neighborFinset_eq_degree _).le.trans (e.cap z))
    rw [card_insert_of_notMem (by simp [hv])] at l
    unfold num; omega
  have rest (z) (hz : z ∈ S \ A) : num H S z ≤ A.card := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    apply card_le_card
    intro w hw
    obtain ⟨adj,ws⟩ := mem_inter.mp hw
    have st := e.strong xy ((H.mem_neighborFinset _ _).mp adj)
    simp only [A,mem_union,mem_inter,mem_neighborFinset] at out ⊢
    grind
  have a := sum_le_sum low
  have b := sum_le_sum rest
  rw [sum_const,smul_eq_mul] at a b
  rw [card_sdiff_of_subset inc] at b
  have sum := sum_sdiff inc (f := num H S)
  rw [twice] at sum
  exact ⟨A.card,card_union_le _ _,card_le_card inc,by omega⟩

theorem out_cap (S : Finset V) (x : V) : num G S x + num H Sᶜ x ≤ Δ := by
  have h : num H Sᶜ x ≤ num G Sᶜ x := card_le_card (inter_subset_inter
    (fun _ l => (G.mem_neighborFinset _ _).mpr (e.sub ((H.mem_neighborFinset _ _).mp l))) Subset.rfl)
  exact (Nat.add_le_add_left h _).trans ((split G S x).le.trans (e.cap x))

end

section
variable (e : Example G H Δ)
include e

theorem needs (S : Finset V) {x y : V} (hx : x ∉ S) (hy : y ∉ S) (xy : H.Adj x y)
    (range : (S.card ≤ 7 ∧ 4*Δ-7 ≤ edges H S) ∨ (S.card ≤ 9 ∧ 7*Δ-21 ≤ edges H S)) :
    Δ-1 ≤ num G S x + num G S y := by
  obtain ⟨a,l,h,b⟩ := contact e S hx hy xy
  by_contra! t
  have le : a ≤ 5 := by have := e.caps; omega
  rcases e.caps with rfl|rfl <;> interval_cases a <;> omega

theorem load (S : Finset V) {x : V} (hx : x ∉ S)
    (range : (S.card ≤ 7 ∧ 4*Δ-7 ≤ edges H S) ∨ (S.card ≤ 9 ∧ 7*Δ-21 ≤ edges H S)) :
    num G S x + num H Sᶜ x * (Δ-1 - num G S x) ≤ ∑ z ∈ Sᶜ, num G S z := by
  let T := H.neighborFinset x ∩ Sᶜ
  have l := sum_le_sum (s := T) (f := fun _ => Δ-1 - num G S x) (g := num G S) (by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    have m := needs e S hx (mem_compl.mp b) ((H.mem_neighborFinset _ _).mp a) range
    omega)
  rw [sum_const,smul_eq_mul] at l
  have inc : insert x T ⊆ Sᶜ := insert_subset_iff.mpr ⟨mem_compl.mpr hx,inter_subset_right⟩
  have h := sum_le_sum_of_subset (f := num G S) inc
  rw [sum_insert (by simp [T])] at h
  exact (Nat.add_le_add_left l _).trans h

theorem all_meet (S : Finset V) (few : (∑ z ∈ Sᶜ, num G S z) ≤ Δ-2)
    (range : (S.card ≤ 7 ∧ 4*Δ-7 ≤ edges H S) ∨ (S.card ≤ 9 ∧ 7*Δ-21 ≤ edges H S)) :
    6*Δ-7 + edges G S ≤ S.card*Δ := by
  have no : edges H Sᶜ ≤ 0 := by
    have z := twice H Sᶜ
    have h : ∑ v ∈ Sᶜ, num H Sᶜ v = 0 := by
      apply sum_eq_zero
      intro v hv
      by_contra! bad
      obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
      obtain ⟨adj,mem⟩ := mem_inter.mp hw
      have a := (H.mem_neighborFinset _ _).mp adj
      have b := needs e S (mem_compl.mp hv) (mem_compl.mp mem) a range
      have t := sum_le_sum_of_subset (f := num G S) (show ({v,w} : Finset V) ⊆ Sᶜ by exact insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr mem⟩)
      have := e.caps
      simp [a.ne] at t
      omega
    omega
  have h := cut_limit G e.cap S
  have le : ∑ v ∈ Sᶜ, num H S v ≤ ∑ v ∈ Sᶜ, num G S v := by
    apply sum_le_sum
    exact fun v _ => card_le_card (inter_subset_inter
      (fun _ l => (G.mem_neighborFinset _ _).mpr (e.sub ((H.mem_neighborFinset _ _).mp l))) Subset.rfl)
  have l := lower e S
  have t := total H S
  rw [e.count] at t
  omega

end

end C10Profile.Six
