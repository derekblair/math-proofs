import MathProofs.Erdos151.RamseyOutsideIncidence
import MathProofs.Erdos151.RamseyBudgetTests

/-! Exclude the last six-blank case at 131 edges. The four-mark
count needs twenty-one edges on the ten doubles, whereas the
neighborhood count in the residual allows only twenty. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem ten_doubles (h : Rows A L) (t : (blank L).card = 6) (p : (once L).card = 18)
    (s : (∑ x, (L x).card) = 38) :
    weighted A (fun x => extra (L x).card) ≤ 40 := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  have one (x) (i : x ∈ U) : w x = 1 := by
    have pos : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := small_labels (L := L) (by omega) x
    change (L x).card - 1 = 1
    omega
  have size : U.card = 10 := by
    have eq : (∑ x ∈ U, w x) = ∑ x, w x := by
      apply sum_subset (subset_univ U)
      intro x _ n
      exact Nat.eq_zero_of_not_pos fun a => n (mem_filter.mpr ⟨mem_univ _,a⟩)
    rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at eq
    have total : (∑ x, w x) = (∑ x, (L x).card) + (blank L).card - 34 := extra_weight L
    omega
  have low (x) (i : x ∈ U) : (neighborsIn A univ x).card ≤ 7 := by
    have pos : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := h.degree x
    omega
  have eq : Heavy.total A w U U = mass A U := by
    unfold Heavy.total mass
    apply sum_congr rfl
    intro x i
    rw [one x i,one_mul,Heavy.load,sum_congr rfl
      (fun y m => one y (mem_neighbors.mp m).1),sum_const,smul_eq_mul,mul_one]
  change weighted A w ≤ 40
  rw [← Heavy.restrict_total]
  exact eq.le.trans (h.thin.ten_low (by simp) (subset_univ _) size low)

set_option synthInstance.maxSize 2048 in
theorem no_six131 (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) : (blank L).card ≠ 6 := by
  intro t
  have only : ∀ z ∈ at131, z.1 = 6 → z.2 = (18,38) := by decide +kernel
  have eq := only _ (listed131 m long ok) t
  have p : (once L).card = 18 := congrArg Prod.fst eq
  have s : (∑ x, (L x).card) = 38 := congrArg Prod.snd eq
  let g := residual_of_layer ok
  have w := ten_doubles (of_layer g ok) t p s
  have bound := pair_bound active_inputs ok g
  rw [g.mass_eq,m,t,p,s] at bound
  omega

def belowSix := at131.filter fun z => decide (z.1 < 6)

theorem belowSix_size : belowSix.length = 41 ∧ belowSix.Nodup := by decide +kernel

theorem listed_belowSix (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ belowSix := by
  have hit := listed131 m long ok
  have cap : ∀ z ∈ at131, z.1 ≤ 6 := by decide +kernel
  exact List.mem_filter.mpr ⟨hit,decide_eq_true (lt_of_le_of_ne (cap _ hit) (no_six131 m long ok))⟩

theorem reduce_belowSix (test : EndpointTest 131 belowSix) : EndpointTest 131 at131 := by
  intro X r out L inv _
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv (listed_belowSix (le_antisymm r.upper r.lower) long ok))

end Erdos151.MarkSums
