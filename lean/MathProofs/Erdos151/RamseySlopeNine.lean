import MathProofs.Erdos151.RamseyDeepFloors
import MathProofs.Erdos151.RamseyTenDoubles

/-! A restoration is also the result of deleting two closed mark
neighborhoods. When the first row has length at most seven the
intermediate order is at least 32. Thus the stronger bound at 26
applies to every pair if the six long rows have at most 39 entries. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label} {K : Label}

local notation "mark" => (fun a : Fin 6 => @Sum.inr Point (Option (Fin 6)) (some a))

theorem order_pair (long : ∀ a, 6 ≤ (row L a).card) (s : (∑ x, (L x).card) ≤ 39)
    (i : K ∈ pairs) : ∃ a b, a ≠ b ∧ K = {a,b} ∧ (row L b).card ≤ 7 := by
  have two := (mem_powersetCard.mp i).2
  have low := sum_le_sum (s := univ \ K) fun a _ => long a
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,two] at low
  have both := sum_sdiff (f := fun a => (row L a).card) (subset_univ K)
  rw [sum_rows] at both
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  rw [sum_insert (show a ∉ ({b} : Label) by simpa using ne),sum_singleton] at both
  by_cases small : (row L b).card ≤ 7
  · exact ⟨a,b,ne,rfl,small⟩
  exact ⟨b,a,ne.symm,pair_comm _ _,by omega⟩

theorem two_deletions (r : ResidualGraph 118 134 X) (L : Point → Label) (a b : Fin 6) :
    dual (rebuild r L) (dual (rebuild r L) univ (mark b)) (mark a) =
      lifted L (univ \ {a,b}) := by
  ext w
  rcases w with x|(_|c)
  · rw [mem_dual,mem_dual,mem_lifted_pt,mem_inside]
    simp only [mem_univ,ne_eq,Sum.inl_ne_inr,not_false_eq_true,rebuild,edges,true_and]
    constructor
    · rintro ⟨hb,ha⟩ j m
      exact mem_sdiff.mpr ⟨mem_univ _,by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact ha m
        exact hb m⟩
    intro u
    exact ⟨fun m => (mem_sdiff.mp (u m)).2 (by simp),
      fun m => (mem_sdiff.mp (u m)).2 (by simp)⟩
  · simp [mem_dual,rebuild,edges,root_not_lifted]
  simp [mem_dual,rebuild,edges,mem_lifted_mark,not_or,and_comm]

theorem raised_line : ∀ n < 29, 18*n ≤ 2*DeepFloors.raised n + 320 := by decide +kernel

set_option synthInstance.maxSize 2048 in
theorem ordered_floor (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X)
    (order : ∃ a b, a ≠ b ∧ K = {a,b} ∧ (row L b).card ≤ 7) :
    18 * (lifted L (univ \ K)).card ≤ mass (rebuild r L) (lifted L (univ \ K)) + 320 := by
  obtain ⟨a,b,ne,rfl,small⟩ := order
  have thin := rebuild_thin ok r
  have m : mark a ∈ dual (rebuild r L) univ (mark b) :=
    mem_dual.mpr ⟨mem_univ _,fun e => ne (mark_injective e),fun e => e⟩
  have size : 32 ≤ (dual (rebuild r L) univ (mark b)).card := by
    have eq := dual_size (G := rebuild r L) (mem_univ (mark b))
    rw [show (univ : Finset World).card = 41 by simp,mark_degree r L b] at eq
    omega
  have cut := thin.away (mem_univ (mark b))
  have low := DeepFloors.raised_floor cut size m
  have high := (cut.away m).excludes ((active_inputs (V := World)).eight29 _)
  rw [two_deletions r L a b] at low high
  have := raised_line _ high
  omega

set_option synthInstance.maxSize 2048 in
theorem pair_floor (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) ≤ 39) (i : K ∈ pairs) :
    18 * (lifted L (univ \ K)).card ≤ mass (rebuild r L) (lifted L (univ \ K)) + 320 :=
  ordered_floor ok r (order_pair long s i)

/- Keep the loss for each omitted pair separate until after summation. -/
set_option synthInstance.maxSize 2048 in
theorem sum_nine_with (r : ResidualGraph 118 134 X) (L : Point → Label)
    (loss : Label → ℕ)
    (floor : ∀ K ∈ pairs, 18 * (lifted L (univ \ K)).card ≤
      mass (rebuild r L) (lifted L (univ \ K)) + 320 + loss K) :
    18 * (∑ x, copies (L x).card) ≤
      edgeTotal r.graph L + 2 * (∑ x, copies (L x).card * (L x).card) + 3720 +
      ∑ K ∈ pairs, loss K := by
  have one (K) (u : K ∈ pairs) :
      18 * (∑ _x ∈ Frozen.inside L (univ \ K), 1) ≤
        mass r.graph (Frozen.inside L (univ \ K)) +
          2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 248 + loss K := by
    have n : (univ \ K).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp u).2]
    have t := floor K u
    rw [rebuild_mass_inside,lifted,card_union_of_disjoint lifted_disjoint,
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ mark_injective,n] at t
    rw [sum_const,smul_eq_mul,mul_one]
    omega
  have total := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,count_edges,
    count_vertices,count_vertices,sum_const,smul_eq_mul] at total
  have n : pairs.card = 15 := by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  rw [n] at total
  simpa only [mul_one] using total

set_option synthInstance.maxSize 2048 in
theorem sum_nine (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) ≤ 39) :
    18 * (∑ x, copies (L x).card) ≤
      edgeTotal r.graph L + 2 * (∑ x, copies (L x).card * (L x).card) + 3720 := by
  simpa only [sum_const_zero,add_zero] using
    sum_nine_with r L (fun _ => 0) (fun _ i => by
      rw [add_zero]
      exact pair_floor ok r long s i)

end Erdos151.MarkSums
