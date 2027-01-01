import MathProofs.Erdos151.RamseyRoot115

/-! Rule out a degree below six at 131 without a floor at degree six.
Charge the capped loss also to the vertex itself. A low vertex consumes
the whole slack and hence leaves no six to which the missing floor applies. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Roots115
open Envelope113 Roots114 Parity103 Parity104

variable {A : SimpleGraph P}

theorem minimum (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 138) :
    ∀ x, 6 ≤ deg A x := by
  let w := fun x => min 2 (loss A x)
  have need (x) (_ : x ∈ univ) : 2 ≤ (∑ y ∈ neighborsIn A univ x, w y) + w x := by
    by_cases big : ∃ y ∈ neighborsIn A univ x, 2 ≤ loss A y
    · obtain ⟨y,i,c⟩ := big
      have hit : w y ≤ ∑ z ∈ neighborsIn A univ x, w z :=
        single_le_sum (fun _ _ => Nat.zero_le _) i
      rw [show w y = 2 from min_eq_left c] at hit
      omega
    push Not at big
    have same (y) (i : y ∈ neighborsIn A univ x) : w y = loss A y :=
      min_eq_right (big y i).le
    rw [sum_congr rfl same]
    change 2 ≤ load A x + min 2 (8 - deg A x)
    have hi : deg A x ≤ 8 := h.deg (mem_univ x)
    have := Parity104.split h x
    have l : deg A x = 7 → 152 ≤ mass A (dual A univ x) := seven x
    have u : deg A x = 8 → 138 ≤ mass A (dual A univ x) := eight x
    omega
  have price : ∀ d ≤ 8, d * min 2 (8-d) + min 2 (8-d) +
      12*(if d ≤ 5 then 1 else 0) + 2*(if d = 6 then 1 else 0) ≤ 8*(8-d) := by decide
  have cost := sum_le_sum (s := univ) fun x i => price _ (h.deg i)
  simp only [sum_add_distrib,← mul_sum,← card_filter] at cost
  change (∑ x, deg A x * w x) + (∑ x, w x) + 12*(low A).card +
    2*(sixes A).card ≤ 8*(∑ x, loss A x) at cost
  rw [Few107.bank h m] at cost
  have total := sum_le_sum need
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,Parity104.count] at total
  have paid : 68 + 12*(low A).card + 2*(sixes A).card ≤ 80 :=
    le_trans (Nat.add_le_add (Nat.add_le_add total le_rfl) le_rfl) cost
  intro x
  by_contra! bad
  have present : x ∈ low A := mem_filter.mpr ⟨mem_univ _,by change deg A x ≤ 5; omega⟩
  have yes := card_pos.mpr (show (low A).Nonempty from ⟨x,present⟩)
  have zero : (sixes A).card = 0 := by omega
  have six : CutFloor103.At A 6 168 := by
    intro y d
    have i : y ∈ sixes A := mem_filter.mpr ⟨mem_univ _,d⟩
    exact (notMem_empty y (card_eq_zero.mp zero ▸ i)).elim
  have := (Parity104.degrees h m six seven eight).1
  omega

theorem exact_credit (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 138) :
    (∑ x, extra (loss A x)) = 3*(sixes A).card := by
  have line (x) (i : x ∈ univ) :
      extra (loss A x) = 3*(if deg A x = 6 then 1 else 0) := by
    have hi : deg A x ≤ 8 := h.deg i
    have lo := minimum h m seven eight x
    change extra (8 - deg A x) = _
    interval_cases deg A x <;> decide
  rw [sum_congr rfl line,← mul_sum,← card_filter]
  rfl

end Erdos151.Roots115
