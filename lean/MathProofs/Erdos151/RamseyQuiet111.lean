import MathProofs.Erdos151.RamseyRadius108

/-! At 131 edges choose a seven such that it and all its neighbors
see precisely two sevens. This does not require the mark inventory. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity103 Parity104

variable {A : SimpleGraph V}

def lowSet (A : SimpleGraph V) := univ.filter fun x => deg A x = 7

def quiet (A : SimpleGraph V) :=
  (lowSet A).filter fun x => load A x = 2 ∧ ∀ y ∈ neighborsIn A univ x, load A y = 2

theorem indicator (h : Thin A univ 8) (d : ∀ x, 7 ≤ deg A x) (x : V) :
    loss A x = if deg A x = 7 then 1 else 0 := by
  have hi : deg A x ≤ 8 := h.deg (mem_univ x)
  have := d x
  change 8 - deg A x = _
  split <;> omega

theorem hits (h : Thin A univ 8) (d : ∀ x, 7 ≤ deg A x) (x : V) :
    (neighborsIn A (lowSet A) x).card = load A x := by
  unfold load
  rw [sum_congr rfl (fun y _ => indicator h d y),← card_filter]
  congr 1
  ext y
  simp [lowSet,mem_neighbors,and_comm]

/-- A vertex with load three spoils at most four choices, itself included.
At load four there is only one exceptional vertex. -/
theorem many (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) (need : ∀ x, 2 ≤ load A x) : 2 ≤ (quiet A).card := by
  let T := lowSet A
  let B := univ.filter fun y => load A y ≠ 2
  have ten : T.card = 10 := by
    have t := Few107.bank h m
    rw [sum_congr rfl (fun x _ => indicator h d x),← card_filter] at t
    exact t
  have cost (y : V) (_ : y ∈ univ) :
      (if load A y ≠ 2 then 1 else 0) + (if load A y ≠ 2 then load A y else 0) ≤
        4 * Radius108.expense A y := by
    have q : loss A y ≤ 1 := by rw [indicator h d]; split <;> decide
    have := need y
    unfold Radius108.expense
    rw [show loss A y - 1 = 0 by omega,mul_zero]
    split <;> omega
  have budget : B.card + links A T B ≤ 8 := by
    have t := sum_le_sum cost
    rw [sum_add_distrib,← card_filter,← sum_filter,← mul_sum,
      Radius108.total h m (fun x _ => need x)] at t
    rw [links_flip,links,sum_congr rfl (fun x _ => hits h d x)]
    exact t
  have each (x : V) (i : x ∈ T) :
      1 ≤ (if x ∈ B then 1 else 0) + (neighborsIn A B x).card +
        (if x ∈ quiet A then 1 else 0) := by
    by_cases bad : x ∈ B
    · rw [ite_eq_left bad]; omega
    by_cases seen : (neighborsIn A B x).Nonempty
    · have := card_pos.mpr seen
      omega
    have good : x ∈ quiet A := by
      refine mem_filter.mpr ⟨i,Classical.byContradiction fun ne => bad (mem_filter.mpr ⟨mem_univ _,ne⟩),?_⟩
      intro y j
      by_contra ne
      exact seen ⟨y,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,(mem_neighbors.mp j).2⟩⟩
    rw [ite_eq_left good]; omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,ten,sum_add_distrib,sum_add_distrib,
    ← card_filter,← card_filter] at t
  have left : (T.filter fun x => x ∈ B).card ≤ B.card :=
    card_le_card fun _ j => (mem_filter.mp j).2
  have right : (T.filter fun x => x ∈ quiet A).card ≤ (quiet A).card :=
    card_le_card fun _ j => (mem_filter.mp j).2
  unfold links at budget
  omega

theorem cut (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) {x : V} (i : x ∈ quiet A) :
    deg A x = 7 ∧ (dual A univ x).card = 26 ∧ mass A (dual A univ x) = 154 ∧
    (neighborsIn A (lowSet A) x).card = 2 ∧
    ∀ y ∈ neighborsIn A univ x, (neighborsIn A (lowSet A) y).card = 2 := by
  obtain ⟨j,t,allY⟩ := mem_filter.mp i
  have seven := (mem_filter.mp j).2
  have n := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at n
  have := Parity104.split h x
  refine ⟨seven,?_,by omega,(hits h d x).trans t,fun y k => (hits h d y).trans (allY y k)⟩
  unfold deg at seven
  omega

end Erdos151.Quiet111
