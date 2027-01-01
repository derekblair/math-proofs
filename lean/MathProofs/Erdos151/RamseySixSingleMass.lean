import MathProofs.Erdos151.RamseyHighSixLimits

/-! If all triples occupy one block, five or six crossing doubles
force at least seven edges among the triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

namespace Profile

theorem single_mass (p : HighSix.Profile A L) (all : block L K = triples L)
    (lo : 2 ≤ (fit L K).card) (hi : (fit L K).card ≤ 3) :
    14 ≤ mass A (triples L) := by
  let C := cross L K
  let F := fit L K
  have sub : F ⊆ twice L := filter_subset _ _
  have size : C.card = 5 ∨ C.card = 6 := by
    change (twice L \ fit L K).card = 5 ∨ (twice L \ fit L K).card = 6
    rw [card_sdiff_of_subset sub,p.eight]
    omega
  have low (x) (i : x ∈ C) : 4 ≤ (neighborsIn A (twice L) x).card := by
    have zero : neighborsIn A (triples L) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y m
      obtain ⟨t,e⟩ := mem_neighbors.mp m
      exact cross_miss i (side_opposite p.rows e (all.symm ▸ t : y ∈ block L K))
    have := p.need x
    rw [zero,card_empty,mem_two.mp (mem_sdiff.mp i).1] at this
    omega
  have demand := sum_le_sum low
  rw [sum_const,smul_eq_mul] at demand
  change C.card*4 ≤ links A C (twice L) at demand
  have cover : C ∪ F = twice L := sdiff_union_of_subset sub
  have dis : Disjoint C F := sdiff_disjoint
  have eq := links_split (G := A) (U := C) dis
  rw [cover,links_self] at eq
  have split := links_join (G := A) dis
  rw [cover] at split
  have cap := LowPairs.mass_bound p.rows.thin.tf C
  have many : 28 ≤ mass A (twice L) := by
    rcases size with n|n <;> rw [n] at cap demand <;> omega
  obtain ⟨_,even⟩ := mass_even A (triples L)
  have := p.costs.2
  omega

theorem single_strict (p : HighSix.Profile A L) (big : 14 ≤ mass A (triples L)) :
    30 < 2*mass A (triples L) + links A (triples L) (twice L) := by
  obtain ⟨x,i,high⟩ : ∃ x ∈ triples L, 3 ≤ (neighborsIn A (triples L) x).card := by
    by_contra! no
    have s := sum_le_sum (s := triples L) fun y m => Nat.le_of_lt_succ (no y m)
    rw [sum_const,smul_eq_mul,p.six] at s
    change mass A (triples L) ≤ 6*2 at s
    omega
  have s := sum_lt_sum (s := triples L) (fun _ m => p.demand m)
    ⟨x,i,by omega⟩
  rw [sum_const,smul_eq_mul,p.six,sum_add_distrib,← mul_sum] at s
  exact s

end Profile

end Erdos151.MarkSums.HighSix
