import MathProofs.Erdos151.RamseyPocketSumGaps

/-! Order the four gaps by successively removing a minimum.
The first three have nine possible values through 79 edges and
fifteen through 80. No enumeration of graphs is used here. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen
namespace PocketSum

def through79 : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,2,2),(1,1,1),(1,1,2)]

def through80 : List (ℕ × ℕ × ℕ) :=
  through79 ++ [(0,0,4),(0,1,3),(0,2,3),(1,1,3),(1,2,2),(2,2,2)]

set_option maxHeartbeats 800000 in
theorem checked :
    ∀ i j : Fin 3, ∀ k : Fin 5, i.val ≤ j.val → j.val ≤ k.val →
      i.val + j.val + 2*k.val ≤ 8 →
      (i.val,j.val,k.val) ∈ through80 ∧
        (i.val + j.val + 2*k.val ≤ 6 → (i.val,j.val,k.val) ∈ through79) := by
  decide +kernel

theorem first_three {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (small : i+j+2*k ≤ 8) :
    (i,j,k) ∈ through80 ∧ (i+j+2*k ≤ 6 → (i,j,k) ∈ through79) :=
  checked ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ij jk small

def OrderedGaps (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) : Prop :=
  let C := B.erase z
  let f := gap A B z
  ∃ a ∈ C, ∃ b ∈ C.erase a, ∃ c ∈ (C.erase a).erase b, ∃ d,
    ((C.erase a).erase b).erase c = {d} ∧ f a ≤ f b ∧ f b ≤ f c ∧ f c ≤ f d ∧
    (f a,f b,f c) ∈ through80 ∧ (mass A (dual A univ z) ≤ 158 → (f a,f b,f c) ∈ through79)

end PocketSum
open PocketSum

theorem PairShape.ordered_gaps {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)}
    {z : Fin 34} (p : PairShape A B z) (cap : mass A (dual A univ z) ≤ 160) :
    OrderedGaps A B z := by
  let C := B.erase z
  let f := gap A B z
  have four : C.card = 4 := by unfold C; rw [card_erase_of_mem p.root,p.five]
  obtain ⟨a,i,ma⟩ := exists_min_image C f (card_pos.mp (by omega))
  have three := card_erase_of_mem i
  obtain ⟨b,j,mb⟩ := exists_min_image (C.erase a) f (card_pos.mp (by omega))
  have two := card_erase_of_mem j
  obtain ⟨c,k,mc⟩ := exists_min_image ((C.erase a).erase b) f (card_pos.mp (by omega))
  have one := card_erase_of_mem k
  obtain ⟨d,eq⟩ := card_eq_one.mp (show (((C.erase a).erase b).erase c).card = 1 by omega)
  have l : d ∈ ((C.erase a).erase b).erase c := eq.symm.subset (mem_singleton_self _)
  have ab := ma b (mem_erase.mp j).2
  have bc := mb c (mem_erase.mp k).2
  have cd := mc d (mem_erase.mp l).2
  have total := p.gap_sum
  change 152 + mass A (pairVertices A B z) + (∑ t ∈ C, f t) = _ at total
  rw [← add_sum_erase _ _ i,← add_sum_erase _ _ j,← add_sum_erase _ _ k,eq,sum_singleton] at total
  obtain ⟨wide,narrow⟩ := first_three ab bc (by omega)
  exact ⟨a,i,b,j,c,k,d,eq,ab,bc,cd,wide,fun e => narrow (by omega)⟩

end Erdos151.Frozen
