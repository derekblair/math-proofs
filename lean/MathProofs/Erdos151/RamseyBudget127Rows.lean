import MathProofs.Erdos151.RamseyCut65Budget

/-! With all degree-eight cuts above 65 edges, a five spends
the entire allowance at 127 edges. Its neighbors would then
be sevens and eights, unable to supply six units of loss. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point}

def loose127 (A : SimpleGraph Point) :=
  univ.filter fun x => (neighborsIn A univ x).card ≤ 6 ∧ ¬ tight A x

theorem allowance127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    (low A).card + 4*(univ.filter fun x => (neighborsIn A univ x).card = 5).card +
      (loose127 A).card ≤ 6 := by
  have t := budget65 h m
  have empty : univ.filter (refund A) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x i => none x (mem_filter.mp i).2
  rw [empty,card_empty,add_zero] at t
  unfold bonus at t
  rw [← card_filter] at t
  exact t

theorem no_fives127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) (x : Point) : 6 ≤ (neighborsIn A univ x).card := by
  by_contra! small
  have := min_five h x
  have five : (neighborsIn A univ x).card = 5 := by omega
  have cost := allowance127 h m none
  have pos := card_pos.mpr (show (univ.filter fun z => (neighborsIn A univ z).card = 5).Nonempty
    from ⟨x,mem_filter.mpr ⟨mem_univ _,five⟩⟩)
  have loose := card_pos.mpr (show (loose127 A).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_univ _,by omega,fun p => by have := p.1; omega⟩⟩)
  have only : (low A).card ≤ 1 := by omega
  have each (y) (i : y ∈ neighborsIn A univ x) : loss A y ≤ 1 := by
    by_contra! bad
    unfold loss at bad
    exact (mem_neighbors.mp i).2.ne (card_le_one_iff.mp only
      (mem_low.mpr (by omega) : x ∈ low A) (mem_low.mpr (by omega) : y ∈ low A))
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,five] at total
  have line := stronger_line h x
  have paid : bonus A x = 1 := by
    simp [bonus,tight,five]
  rw [paid] at line
  have := around h x
  omega

theorem distribution127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    2*(sixes A).card + (sevens A).card = 18 := by
  have each (y) (i : y ∈ (univ : Finset Point)) :
      (neighborsIn A univ y).card + 2*(if y ∈ sixes A then 1 else 0) +
        (if y ∈ sevens A then 1 else 0) = 8 := by
    have := no_fives127 h m none y
    have := h.deg i
    simp only [mem_sixes,mem_sevens]
    split_ifs <;> omega
  have t := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  unfold mass at m
  omega

theorem demand127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) (x : Point) :
    3 + (if x ∈ sixes A then 1 else 0) + (if x ∈ sevens A then 1 else 0) ≤
      ∑ y ∈ neighborsIn A univ x, loss A y := by
  have lo := no_fives127 h m none x
  have hi := h.deg (mem_univ x)
  have line := line65 h x
  rw [if_neg (none x)] at line
  have cut := h.mass_split (mem_univ x)
  have row := around h x
  simp only [mem_sixes,mem_sevens]
  simp only [mem_low] at line
  rcases (show (neighborsIn A univ x).card = 6 ∨ (neighborsIn A univ x).card = 7 ∨
      (neighborsIn A univ x).card = 8 by omega) with d|d|d <;>
    rw [d] at line row ⊢ <;> split_ifs at line ⊢ <;> omega

end Erdos151.MarkSums.WalkDeficit
