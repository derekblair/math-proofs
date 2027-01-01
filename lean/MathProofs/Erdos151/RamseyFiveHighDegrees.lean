import MathProofs.Erdos151.RamseyFiveHighShape

/-! In the three remaining cases with five blanks and 23 private
vertices, a five at 129 edges must be a center. At 130 edges every
vertex outside the positive support has degree eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem five_center (h : Rows A L) (m : mass A univ = 258)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 41)
    (x : Point) (five : (neighborsIn A univ x).card = 5) :
    Center A L x ∧ ∀ y, Center A L y → y = x := by
  have := count_triples (high_small h p.ge (by omega))
  have total := spare_total h
  have bound := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (insert x (neighborsIn A univ x)))
  have out : x ∉ neighborsIn A univ x := fun j => (mem_neighbors.mp j).2.ne rfl
  have pay : spare A L x = 8 - (5 + 2*(if x ∈ triples L then 1 else 0)) := by
    rw [spare,five]
  rw [sum_insert out,pay] at bound
  have i : x ∈ triples L := by
    by_contra no
    rw [if_neg no] at bound
    omega
  rw [if_pos i] at bound
  have center : Center A L x := by
    refine ⟨i,?_⟩
    by_contra! few
    have := spare_need h m five (by omega)
    omega
  exact ⟨center,fun _ j => Five128.unique_center h t p j center⟩

private theorem outside_price : ∀ i ≤ 3, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    let a := 2*d + 6*(if i = 3 then 1 else 0) + 2*(if i = 2 then 1 else 0)
    a ≤ gain i d + 16 ∧ (i ≤ 1 → d < 8 → a+5 ≤ gain i d + 16) := by
  decide +kernel

theorem outside_gain (h : Rows A L) (m : mass A univ = 260)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 40)
    (x : Point) (outside : (L x).card ≤ 1) (low : (neighborsIn A univ x).card < 8) :
    13 ≤ gains A L := by
  have small := high_small h p.ge (by omega)
  have each (z : Point) (i : z ∈ univ) :
      2*(neighborsIn A univ z).card + 6*(if z ∈ triples L then 1 else 0) +
          2*(if z ∈ twice L then 1 else 0) + 5*(if z ∈ ({x} : Finset Point) then 1 else 0) ≤
        gain (L z).card (neighborsIn A univ z).card + 16 := by
    have a := outside_price _ (small z) _ (h.thin.deg i) (min_five h.thin z) (h.degree z)
    simp only [mem_triple,twice,mem_filter,mem_univ,true_and,mem_singleton]
    by_cases eq : z = x
    · subst z
      rw [if_pos rfl,mul_one]
      exact a.2 outside low
    rw [if_neg eq,mul_zero,add_zero]
    exact a.1
  have line := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    card_singleton,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at line
  have := count_triples small
  have := exact_doubles h
  unfold mass at m
  unfold gains
  omega

set_option synthInstance.maxSize 2048 in
theorem outside_eight {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 260) (t : (blank L).card = 5) (p : (once L).card = 23)
    (s : 40 ≤ (∑ z, (L z).card)) (upper : (∑ z, (L z).card) ≤ 41) (x : Point) :
    (neighborsIn g.graph univ x).card = 8 ↔ (L x).card ≤ 1 := by
  have h := of_layer g ok
  have := h.degree x
  have := h.thin.deg (mem_univ x)
  refine ⟨fun _ => by omega,?_⟩
  intro outside
  by_cases last : (∑ z, (L z).card) = 41
  · have pay := single_le_sum (f := spare g.graph L) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [(perfect h m t p last).2.1,spare,if_neg (show x ∉ triples L by rw [mem_triple]; omega)] at pay
    omega
  have forty : (∑ z, (L z).card) = 40 := by omega
  by_contra ne
  have := outside_gain h m t p forty x outside (by omega)
  have := Five128.blank_four h (covers_blanks ok) t p
  have := exact_ledger h
  have := blank_load_sum g.graph L
  have := gain_fee h
  have := sum_nine_through41 ok g long upper
  have := (Five128.short_rows h t p forty (high_small h p.ge (by omega)) (by omega)).1
  omega

end Erdos151.MarkSums.Five129
