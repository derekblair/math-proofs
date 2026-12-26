import MathProofs.Erdos151.RamseyMarkWeights

/-! Restore four marks in every possible way and add the resulting
fifteen cap-seven inequalities. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums

abbrev World := Point ⊕ Option (Fin 6)
def pairs := (univ : Label).powersetCard 2

theorem occurrences (D : Label) :
    (pairs.filter fun K => D ⊆ univ \ K).card = copies D.card := by
  have eq : (pairs.filter fun K => D ⊆ univ \ K) = (univ \ D).powersetCard 2 := by
    ext K
    rw [mem_filter,pairs,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,n⟩,s⟩
      exact ⟨fun x u => mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_sdiff.mp (s m)).2 u⟩,n⟩
    rintro ⟨s,n⟩
    exact ⟨⟨subset_univ _,n⟩,fun x u =>
      mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_sdiff.mp (s m)).2 u⟩⟩
  rw [eq,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,copies]

theorem count_vertices (L : Point → Label) (f : Point → ℕ) :
    (∑ K ∈ pairs, ∑ x ∈ Frozen.inside L (univ \ K), f x) =
      ∑ x, copies (L x).card * f x := by
  simp only [Frozen.inside,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,smul_eq_mul,occurrences]

theorem mass_as_sum (A : SimpleGraph Point) (L : Point → Label) (U : Label) :
    mass A (Frozen.inside L U) = ∑ x, ∑ y ∈ neighborsIn A univ x,
      if L x ∪ L y ⊆ U then 1 else 0 := by
  unfold mass
  rw [Frozen.inside,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : L x ⊆ U
  · rw [if_pos hx,← card_filter]
    congr 1
    ext y
    simp only [mem_neighbors,mem_filter,mem_univ,true_and,union_subset_iff,hx]
    exact and_comm
  rw [if_neg hx]
  symm
  exact sum_eq_zero fun y _ => if_neg fun h => hx (subset_union_left.trans h)

theorem count_edges (A : SimpleGraph Point) (L : Point → Label) :
    (∑ K ∈ pairs, mass A (Frozen.inside L (univ \ K))) = edgeTotal A L := by
  simp only [mass_as_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_filter,occurrences]

variable {X : Point → Finset Point} {L : Point → Label}

/-- Ordered incidences available above the supporting line. -/
def surplus (n : ℕ) := 2 * ActiveCuts.seven n + 374 - 20 * n

def restoredOrder (L : Point → Label) (K : Label) :=
  (Frozen.inside L (univ \ K)).card + 4

def pairSurplus (L : Point → Label) (K : Label) := surplus (restoredOrder L K)

def ValidSurplus (f : ℕ → ℕ) : Prop :=
  ∀ {G : SimpleGraph World} {T : Finset World}, Thin G T 7 →
    20 * T.card + f T.card ≤ mass G T + 374

theorem lower_line_surplus (p : ActiveCuts.Inputs World) {G : SimpleGraph World} {T : Finset World}
    (h : Thin G T 7) : 20 * T.card + surplus T.card ≤ mass G T + 374 := by
  have size := h.excludes (p.eight29 T)
  have check : ∀ n < 29, 20 * n ≤ 2 * ActiveCuts.seven n + 374 := by decide +kernel
  have := check T.card size
  have := p.lowerSeven h
  unfold surplus
  omega

theorem lower_line (p : ActiveCuts.Inputs World) {G : SimpleGraph World} {T : Finset World}
    (h : Thin G T 7) : 20 * T.card ≤ mass G T + 374 :=
  (Nat.le_add_right _ _).trans (lower_line_surplus p h)

set_option synthInstance.maxSize 2048 in
theorem sum_lines_with (f : ℕ → ℕ) (valid : ValidSurplus f)
    (ok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X) :
    20 * (∑ x, copies (L x).card) + (∑ K ∈ pairs, f (restoredOrder L K)) ≤
      edgeTotal r.graph L + 2 * (∑ x, copies (L x).card * (L x).card) + 4410 := by
  have one (K) (u : K ∈ pairs) :
      20 * (∑ _x ∈ Frozen.inside L (univ \ K), 1) + f (restoredOrder L K) ≤
        mass r.graph (Frozen.inside L (univ \ K)) +
          2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 294 := by
    have n : (univ \ K).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp u).2]
    have h := Frozen.rebuild_thin_inside ok r (univ \ K)
    rw [n] at h
    have z := valid h
    rw [Frozen.rebuild_mass_inside,Frozen.lifted,card_union_of_disjoint Frozen.lifted_disjoint,
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Frozen.mark_injective,n] at z
    rw [sum_const,smul_eq_mul,mul_one,restoredOrder]
    omega
  have total := sum_le_sum one
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,count_edges,
    count_vertices,count_vertices,sum_const,smul_eq_mul] at total
  have n : pairs.card = 15 := by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  rw [n] at total
  simpa only [mul_one] using total

set_option synthInstance.maxSize 2048 in
theorem sum_lines_surplus (p : ActiveCuts.Inputs World)
    (ok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X) :
    20 * (∑ x, copies (L x).card) + (∑ K ∈ pairs, pairSurplus L K) ≤
      edgeTotal r.graph L + 2 * (∑ x, copies (L x).card * (L x).card) + 4410 :=
  sum_lines_with surplus (fun h => lower_line_surplus p h) ok r

set_option synthInstance.maxSize 2048 in
theorem sum_lines (p : ActiveCuts.Inputs World)
    (ok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X) :
    20 * (∑ x, copies (L x).card) ≤
      edgeTotal r.graph L + 2 * (∑ x, copies (L x).card * (L x).card) + 4410 :=
  (Nat.le_add_right _ _).trans (sum_lines_surplus p ok r)

end Erdos151.MarkSums
