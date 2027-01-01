import MathProofs.Erdos151.RamseyFourMarks
import MathProofs.Erdos151.RamseyActiveTests

/-! A necessary inequality involving only the ordered edge count,
the number of blanks, the number of private vertices and the number of incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

def rate (t p s : ℕ) := if s + 2*t + p = 68 then 7 else 10

def Pass (m t p s : ℕ) : Prop :=
  4 * (2589 + 9*t + 3*p) ≤
    28*m + 88*s + 4 * (rate t p s * (306 - (m+s+t))) + t^2 + (s+t-34)^2

def rejected131 : List (ℕ × ℕ × ℕ) :=
  [(4,23,37), (4,24,36), (4,24,37), (5,21,37), (5,22,37),
   (6,19,37), (6,20,36), (6,20,37), (6,21,37), (6,21,38),
   (7,17,37), (7,18,36), (7,18,37), (7,19,36), (7,19,37), (8,16,36), (8,17,36)]

def rejected132 : List (ℕ × ℕ × ℕ) :=
  [(4,23,37), (4,24,37), (5,21,37), (5,22,37), (6,20,36)]

theorem exclude131 : ∀ u ∈ rejected131, ¬ Pass 262 u.1 u.2.1 u.2.2 := by
  unfold Pass
  decide +kernel

theorem exclude132 : ∀ u ∈ rejected132, ¬ Pass 264 u.1 u.2.1 u.2.2 := by
  unfold Pass
  decide +kernel

variable {A : SimpleGraph Point} {L : Point → Label}

theorem empty_weight (L : Point → Label) :
    (∑ x, zeroWt (L x).card) = (blank L).card := by
  simp only [zeroWt,blank,card_filter]

theorem extra_weight (L : Point → Label) :
    (∑ x, extra (L x).card) = (∑ x, (L x).card) + (blank L).card - 34 := by
  have each (x : Point) (_ : x ∈ univ) :
      extra (L x).card + 1 = (L x).card + zeroWt (L x).card := by
    unfold extra zeroWt
    split <;> omega
  have t := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    empty_weight] at t
  omega

theorem small_labels (eq : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 68)
    (x : Point) : (L x).card ≤ 2 := by
  by_contra! big
  have each (v : Point) (_ : v ∈ univ) :
      2 ≤ (L v).card + 2 * zeroWt (L v).card + if v ∈ once L then 1 else 0 := by
    simp only [mem_once,zeroWt]
    split_ifs <;> omega
  have t := sum_lt_sum each ⟨x,mem_univ _,by omega⟩
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    ← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter] at t
  omega

set_option maxHeartbeats 800000 in
theorem vertex_table_flex : ∀ i ≤ 6, ∀ d ≤ 8, d + i ≤ 9 → ∀ r ≤ 10,
    (r = 10 ∨ (r = 7 ∧ i ≤ 2) ∨ (r = 9 ∧ 6 ≤ d+i)) →
    141 + 9 * zeroWt i + 3 * (if i = 1 then 1 else 0) + copies i * i +
        r * (d + i + zeroWt i) ≤
      10 * copies i + d * charge i + 22 * i + r * 9 := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem vertex_table : ∀ i ≤ 6, ∀ d ≤ 8, d + i ≤ 9 → ∀ r ≤ 10,
    (r = 10 ∨ (r = 7 ∧ i ≤ 2)) →
    141 + 9 * zeroWt i + 3 * (if i = 1 then 1 else 0) + copies i * i +
        r * (d + i + zeroWt i) ≤
      10 * copies i + d * charge i + 22 * i + r * 9 := by
  intro i u d v lo r hi choice
  exact vertex_table_flex i u d v lo r hi (choice.imp_right Or.inl)

theorem vertex_bound_flex (h : Rows A L) {r : ℕ}
    (choice : ∀ x, r = 10 ∨ (r = 7 ∧ (L x).card ≤ 2) ∨
      (r = 9 ∧ 6 ≤ (neighborsIn A univ x).card + (L x).card)) :
    4794 + 9 * (blank L).card + 3 * (once L).card + (∑ x, copies (L x).card * (L x).card) +
      r * (mass A univ + (∑ x, (L x).card) + (blank L).card) ≤
    10 * (∑ x, copies (L x).card) + fees A L + 22 * (∑ x, (L x).card) + r * 306 := by
  have each (x : Point) (_ : x ∈ univ) :
      141 + 9 * zeroWt (L x).card + 3 * (if x ∈ once L then 1 else 0) +
        copies (L x).card * (L x).card +
        r * ((neighborsIn A univ x).card + (L x).card + zeroWt (L x).card) ≤
      10 * copies (L x).card + (neighborsIn A univ x).card * charge (L x).card +
        22 * (L x).card + r * 9 := by
    simp only [mem_once]
    exact vertex_table_flex _ (by simpa using card_le_univ (L x)) _ (h.thin.deg (mem_univ _))
      (h.degree x) r (by have := choice x; omega) (choice x)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    empty_weight,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold fees mass
  omega

theorem vertex_bound (h : Rows A L) {r : ℕ}
    (choice : r = 10 ∨ (r = 7 ∧ ∀ x, (L x).card ≤ 2)) :
    4794 + 9 * (blank L).card + 3 * (once L).card + (∑ x, copies (L x).card * (L x).card) +
      r * (mass A univ + (∑ x, (L x).card) + (blank L).card) ≤
    10 * (∑ x, copies (L x).card) + fees A L + 22 * (∑ x, (L x).card) + r * 306 :=
  vertex_bound_flex h fun x => choice.imp_right fun a => Or.inl ⟨a.1,a.2 x⟩

set_option synthInstance.maxSize 2048 in
theorem necessary {X : Point → Finset Point} (p : ActiveCuts.Inputs World)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have b := weighted_bound h.thin.tf (fun x => zeroWt (L x).card)
  have w := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [empty_weight] at b
  rw [extra_weight] at w
  have a := edge_bound h
  have u := sum_lines p ok g
  have cap := h.budget
  rw [← g.mass_eq]
  unfold Pass rate
  split
  next eq =>
    have := vertex_bound h (r := 7) (Or.inr ⟨rfl,small_labels eq⟩)
    omega
  next =>
    have := vertex_bound h (r := 10) (Or.inl rfl)
    omega

/-- This test can be used for any part of the long-row range from 125 to 132. -/
def Test (lo hi : ℕ) : Prop :=
  ∀ X : Point → Finset Point, ResidualGraph lo hi X → ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    layerTest 9 6 30 118 134 X L false = false

theorem Test.apply {lo hi : ℕ} (t : Test lo hi) (p : ActiveCuts.Inputs World)
    {X : Point → Finset Point} (r : ResidualGraph lo hi X) (out : ¬ Contains34 X)
    (inv : PartnerInventory L (∑ i, (X i).card)) :
    layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true => exact ok.symm.trans (t X r out L inv (necessary p ok))

end Erdos151.MarkSums

namespace Erdos151

theorem bound_from_mark_sums {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (f : ActiveCuts.Inputs (Fin 34))
    (p : ActiveCuts.Inputs MarkSums.World) (short : OrientedShortFrom 125)
    (sparse : MarkSums.Test 125 130) (first : MarkSums.Test 131 131)
    (second : MarkSums.Test 132 132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_125 G hk n h f short
    (fun _ r out _ _ inv _ _ => sparse.apply p r out inv)
    (fun _ r out _ _ inv _ _ => first.apply p r out inv)
    (fun _ r out _ _ inv _ => second.apply p r out inv)

end Erdos151
