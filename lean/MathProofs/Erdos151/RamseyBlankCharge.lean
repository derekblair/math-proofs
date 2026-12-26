import MathProofs.Erdos151.RamseyMarkSums

/-! Keep the negative contributions from blanks next to larger labels.
In one orientation of an edge these pay for contacts with the six marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem six_contacts (c : CoversBlanks A L) {x : Point} (m : x ∈ blank L) :
    6 ≤ ∑ y ∈ neighborsIn A univ x, (L y).card := by
  have sub : (univ : Label) ⊆ (neighborsIn A univ x).biUnion L := by
    intro a _
    obtain ⟨y,i⟩ := c a x m
    obtain ⟨j,e⟩ := mem_neighbors.mp i
    exact mem_biUnion.mpr ⟨y,mem_neighbors.mpr ⟨mem_univ _,e⟩,(mem_filter.mp j).2⟩
  have := (card_le_card sub).trans card_biUnion_le
  simpa only [card_univ,Fintype.card_fin] using this

theorem directed_cost : ∀ i ≤ 6, ∀ j ≤ 6, i+j ≤ 6 →
    copies (i+j) + charge i + charge j + zeroWt i * j ≤
      14 + extra i * extra j + zeroWt i := by
  decide +kernel

/-- Keep the entire cost of the marks seen from blank vertices.
Different applications give different lower bounds for this sum. -/
theorem contact_ledger (h : Rows A L) :
    edgeTotal A L + 2 * fees A L + (∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) ≤
      14 * mass A univ + weighted A (fun x => extra (L x).card) + 8 * (blank L).card := by
  have each (x : Point) (_ : x ∈ (univ : Finset Point)) :
      (∑ y ∈ neighborsIn A univ x, copies (L x ∪ L y).card) +
      (neighborsIn A univ x).card * charge (L x).card +
      (∑ y ∈ neighborsIn A univ x, charge (L y).card) +
      (if (L x).card = 0 then ∑ y ∈ neighborsIn A univ x, (L y).card else 0) ≤
      (neighborsIn A univ x).card * 14 +
      (∑ y ∈ neighborsIn A univ x, extra (L x).card * extra (L y).card) +
      8 * zeroWt (L x).card := by
    have edge (y) (u : y ∈ neighborsIn A univ x) :
        copies (L x ∪ L y).card + charge (L x).card + charge (L y).card +
        zeroWt (L x).card * (L y).card ≤ 14 + extra (L x).card * extra (L y).card +
        zeroWt (L x).card := by
      have sz : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
      rw [card_union_of_disjoint (h.apart x y (mem_neighbors.mp u).2)] at sz ⊢
      exact directed_cost _ (by omega) _ (by omega) sz
    have t := sum_le_sum edge
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at t
    simp only [← mul_sum] at t ⊢
    by_cases z : (L x).card = 0
    · have := h.thin.deg (mem_univ x)
      simp only [zeroWt,if_pos z,one_mul,mul_one] at t ⊢
      omega
    simpa only [zeroWt,if_neg z,zero_mul,mul_zero,add_zero] using t
  have t := sum_le_sum each
  simp only [sum_add_distrib] at t
  have blanks : (∑ x, 8 * zeroWt (L x).card) = 8 * (blank L).card := by
    rw [← mul_sum,empty_weight]
  rw [charge_flip,fourteen_mass,blanks,← sum_filter] at t
  rw [two_mul,← add_assoc]
  exact t

theorem contact_bound (h : Rows A L) (c : CoversBlanks A L) :
    edgeTotal A L + 2 * fees A L ≤ 14 * mass A univ +
      weighted A (fun x => extra (L x).card) + 2 * (blank L).card := by
  have low := sum_le_sum (s := blank L) fun _ m => six_contacts c m
  rw [sum_const,smul_eq_mul] at low
  have := contact_ledger h
  omega

def ContactPass (m t p s : ℕ) : Prop :=
  4 * (2589 + 9*t + 3*p) ≤
    28*m + 88*s + 4 * (rate t p s * (306 - (m+s+t))) + 4*t + (s+t-34)^2

set_option synthInstance.maxSize 2048 in
theorem contact_necessary {X : Point → Finset Point} (p : ActiveCuts.Inputs World)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have w := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [extra_weight] at w
  have a := contact_bound h (covers_blanks ok)
  have u := sum_lines p ok g
  have cap := h.budget
  rw [← g.mass_eq]
  unfold ContactPass rate
  split
  next eq =>
    have := vertex_bound h (r := 7) (Or.inr ⟨rfl,small_labels eq⟩)
    omega
  next =>
    have := vertex_bound h (r := 10) (Or.inl rfl)
    omega

set_option synthInstance.maxSize 2048 in
theorem contact131 {X : Point → Finset Point} (p : ActiveCuts.Inputs World)
    (m : (∑ x, (X x).card) = 262) (t : (blank L).card = 6) (q : (once L).card = 20)
    (s : (∑ x, (L x).card) = 38) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := contact_necessary p ok
    rw [m,t,q,s] at h
    exact absurd h (by unfold ContactPass; decide +kernel)

end Erdos151.MarkSums
