import MathProofs.Erdos151.RamseyHighSixLimits

/-! In a tight six-triple layer at 46 or 47 incidences, five common
entries require two full rows and the higher incidence count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

structure Tight (A : SimpleGraph Point) (L : Point → Label) : Prop extends HighSix.Profile A L where
  low_sum : 46 ≤ ∑ z, (L z).card
  high_sum : (∑ z, (L z).card) ≤ 47
  shared : ∀ a b : Fin 6, a ≠ b → 5 ≤ (row L a ∩ row L b).card →
    47 ≤ (∑ z, (L z).card) ∧ 8 ≤ (row L a).card

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem tight_of_layer {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (p : HighSix.Profile g.graph L) (m : mass g.graph univ = 252)
    (eq : (∑ z, (L z).card) + (blank L).card = 54)
    (lo : 46 ≤ ∑ z, (L z).card) (hi : (∑ z, (L z).card) ≤ 47) : Tight g.graph L := by
  refine ⟨p,lo,hi,?_⟩
  intro a b ne many
  let U := row L a ∪ row L b
  let C := row L a ∩ row L b
  have sub : C ⊆ U := fun _ i => mem_union_left _ (mem_inter.mp i).1
  have size : U.card + C.card = (row L a).card + (row L b).card := card_union_add_card_inter _ _
  have := p.rows.thin.cap _ (subset_univ _) (p.rows.row_ind a)
  have := p.rows.thin.cap _ (subset_univ _) (p.rows.row_ind b)
  change 5 ≤ C.card at many
  have n : (univ \ ({a,b} : Label)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  have cut := rebuild_thin_inside ok g (univ \ {a,b})
  rw [n] at cut
  have top := cut.excludes ((active_inputs (V := World)).eight29 _)
  have count : (lifted L (univ \ {a,b})).card + U.card = 38 := by
    rw [lifted,card_union_of_disjoint lifted_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ mark_injective,n,row_complement,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    unfold U at size ⊢
    omega
  have cost := exact_row_cost p.rows (by omega) a b
  dsimp only at cost
  rw [exclusive_mass p.rows] at cost
  have few := (LowPairs.mass_bound p.rows.thin.tf (U \ C)).trans
    (Nat.pow_le_pow_left (show (U \ C).card ≤ 6 by rw [card_sdiff_of_subset sub]; omega) 2)
  change mass g.graph (univ \ U) + 2 * (∑ z ∈ univ \ U, (L z).card) + 18 * U.card =
    mass g.graph univ + 2 * (∑ z, (L z).card) + mass g.graph (U \ C) at cost
  have eleven : U.card = 11 := by
    by_contra h
    have floor := (active_inputs (V := World)).at28 cut (by omega)
    rw [rebuild_mass_inside,row_complement] at floor
    unfold U at *
    omega
  have floor := (active_inputs (V := World)).at27 cut (by omega)
  rw [rebuild_mass_inside,row_complement] at floor
  unfold U at *
  omega

theorem Tight.row_le (p : Tight A L) (a : Fin 6) : (row L a).card ≤ 8 :=
  p.rows.thin.cap _ (subset_univ _) (p.rows.row_ind a)

theorem Tight.short_set (p : Tight A L) (S : Label)
    (short : ∀ a ∈ S, (row L a).card ≤ 7) :
    (∑ z, (L z).card) + S.card ≤ 48 := by
  have each (a : Fin 6) (_ : a ∈ univ) : (row L a).card + (if a ∈ S then 1 else 0) ≤ 8 := by
    split
    next i => have := short a i; omega
    exact p.row_le a
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_rows,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

end Erdos151.MarkSums.HighSix
