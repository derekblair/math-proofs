import MathProofs.Erdos151.RamseyEarlierFloors
import MathProofs.Erdos151.RamseyBudgetTests

/-! The only six-blank triple at 131 edges forces every restoration to
have at least 25 vertices. At most two of the fifteen can have order 25. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen ActiveCuts.RowMasks.CutSearch.PackedCuts

def improved (n : ℕ) :=
  if n = 22 then 18 else if n = 23 then 12 else if n = 24 then 6 else surplus n

theorem improved_valid : ValidSurplus improved := by
  intro G T h
  unfold improved
  split_ifs with a b c
  · have := sevenAt22 h a
    omega
  · have := sevenAt23 h b
    omega
  · have := sevenAt24 h c
    omega
  exact lower_line_surplus active_inputs h

variable {X : Point → Finset Point} {L : Point → Label}

theorem restored_total (t : (blank L).card = 6) (p : (once L).card = 18)
    (s : (∑ x, (L x).card) = 38) : ∑ K ∈ pairs, restoredOrder L K = 390 := by
  have table : ∀ i ≤ 2, copies i = 6 + 9 * zeroWt i + 4 * (if i = 1 then 1 else 0) := by
    decide +kernel
  have each (x : Point) (_ : x ∈ univ) :
      copies (L x).card = 6 + 9 * zeroWt (L x).card + 4 * (if x ∈ once L then 1 else 0) := by
    simp only [mem_once]
    exact table _ (small_labels (L := L) (by omega) x)
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← mul_sum,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter,t,p] at total
  have eq := count_vertices L (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  have num : pairs.card = 15 := by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  unfold restoredOrder
  rw [sum_add_distrib,sum_const,smul_eq_mul,num,eq]
  omega

def Restored (L : Point → Label) : Prop :=
  (∑ K ∈ pairs, restoredOrder L K) = 390 ∧
  (∀ K ∈ pairs, 25 ≤ restoredOrder L K) ∧
    (pairs.filter fun K => restoredOrder L K = 25).card ≤ 2

set_option maxHeartbeats 2000000 in
theorem restored_of_sum (totalOrder : (∑ K ∈ pairs, restoredOrder L K) = 390)
    (small : (∑ K ∈ pairs, improved (restoredOrder L K)) ≤ 8)
    (heavy : 6 ≤ (∑ K ∈ pairs, improved (restoredOrder L K)) →
      4 ≤ ∑ K ∈ pairs, pairSurplus L K) : Restored L := by
  refine ⟨totalOrder,?_,?_⟩
  · intro K i
    by_contra! few
    have table : ∀ n < 24, 10 ≤ improved n := by decide +kernel
    have alone := single_le_sum (f := fun J => improved (restoredOrder L J))
      (fun _ _ => Nat.zero_le _) i
    have eq : restoredOrder L K = 24 := by
      by_contra ne
      have := table (restoredOrder L K) (by omega)
      omega
    have cost : improved (restoredOrder L K) = 6 := by rw [eq]; decide
    have before := heavy (by omega)
    rw [← add_sum_erase _ _ i] at small before
    have zero : ∑ J ∈ pairs.erase K, pairSurplus L J = 0 := by
      apply sum_eq_zero
      intro J j
      have term := single_le_sum (f := fun R => improved (restoredOrder L R))
        (fun _ _ => Nat.zero_le _) j
      have limit : restoredOrder L J ≤ 38 := by
        have t := card_le_univ (Frozen.inside L (univ \ J))
        rw [Fintype.card_fin] at t
        unfold restoredOrder
        omega
      have gap : ∀ n ≤ 38, improved n ≤ 2 → surplus n = 0 := by decide +kernel
      exact gap _ limit (by omega)
    have old : pairSurplus L K = 2 := by rw [pairSurplus,eq]; decide
    omega
  let D := pairs.filter fun K => restoredOrder L K = 25
  have each (K) (i : K ∈ D) : 4 ≤ improved (restoredOrder L K) := by
    rw [(mem_filter.mp i).2]
    decide
  have sub : D ⊆ pairs := filter_subset _ _
  have bound := sum_le_sum_of_subset (f := fun K => improved (restoredOrder L K)) sub
  have total := (sum_le_sum each).trans bound
  rw [sum_const,smul_eq_mul] at total
  change D.card ≤ 2
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem six_restored (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (t : (blank L).card = 6) :
    Restored L := by
  have only : ∀ z ∈ at131, z.1 = 6 → z.2 = (18,38) := by decide +kernel
  have eq := only _ (listed131 m long ok) t
  have p : (once L).card = 18 := congrArg Prod.fst eq
  have s : (∑ x, (L x).card) = 38 := congrArg Prod.snd eq
  let g := residual_of_layer ok
  have h := of_layer g ok
  have w := weighted_bound h.thin.tf (fun x => extra (L x).card)
  have bound := pair_bound_with improved improved_valid ok g
  rw [g.mass_eq,m,t,p,s] at bound
  rw [extra_weight,s,t] at w
  refine restored_of_sum (restored_total t p s) (by omega) ?_
  intro cost
  exact weighted_surplus (limit := 25) h long (.inl ⟨t,rfl⟩) s (by omega)

/-- At 131 edges one can additionally restrict the six-blank case. -/
def RestoredTest : Prop :=
  ∀ X : Point → Finset Point, ResidualGraph 131 131 X → ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ at131 →
    ((blank L).card = 6 → Restored L) →
    layerTest 9 6 30 118 134 X L false = false

theorem RestoredTest.reduce (test : RestoredTest) : EndpointTest 131 at131 := by
  intro X r out L inv hit
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv hit (six_restored (le_antisymm r.upper r.lower) long ok))

end Erdos151.MarkSums

namespace Erdos151
open MarkSums

theorem bound_from_restored_tests {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : OrientedShortFrom 125) (sparse : MarkSums.Test 125 130)
    (first : RestoredTest) (second : EndpointTest 132 at132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_125_tests G hk n h short sparse first.reduce second

end Erdos151
