import MathProofs.Erdos151.RamseyHighSixSides

/-! Two crossing doubles per mark when all six triples occupy one block. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem full_row (p : Full A L) (a : Fin 6) : (row L a).card = 8 := by
  have cap (b : Fin 6) (_ : b ∈ univ) := p.rows.thin.cap _ (subset_univ _) (p.rows.row_ind b)
  by_contra ne
  have s := sum_lt_sum cap ⟨a,mem_univ _,lt_of_le_of_ne (cap a (mem_univ _)) ne⟩
  have total : (∑ b, (row L b).card) = ∑ x, (L x).card := by
    simp only [row,card_filter]
    rw [sum_comm]
    simp
  rw [total,p.sum_eq,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at s
  omega

def cross (L : Point → Label) (K : Label) := twice L \ fit L K

theorem cross_miss (p : Full A L) (i : x ∈ cross L K) :
    ¬ OnSide (L x) K := fun s =>
  (mem_sdiff.mp i).2 (mem_filter.mpr ⟨(mem_sdiff.mp i).1,s⟩)

theorem cross_count (p : Full A L) (k : K.card = 3) (all : block L K = triples L)
    (six : (cross L K).card = 6) (a : Fin 6) :
    ((cross L K).filter fun x => a ∈ L x).card ≤ 2 := by
  let C := cross L K
  let S := univ \ C
  have sides (x) (i : x ∈ S) : OnSide (L x) K := by
    by_cases one : (L x).card ≤ 1
    · exact side_small _ one
    by_cases d : (L x).card = 2
    · by_contra no
      exact (mem_sdiff.mp i).2 (mem_sdiff.mpr ⟨mem_two.mpr d,fun u => no (mem_filter.mp u).2⟩)
    exact side_of_block (by rw [all,mem_triple]; have := p.small x; omega)
  have low (b : Fin 6) (_ : b ∈ univ) : 2 ≤ (C.filter fun x => b ∈ L x).card := by
    have cap : (S.filter fun x => b ∈ L x).card ≤ 6 := by
      by_cases i : b ∈ K
      · have h := cell_row_on (S := S) (K := K) (J := K) p.rows k k
          (fun z j => .inl (sides z j)) b (mem_inter.mpr ⟨i,i⟩)
        rw [inter_self,k] at h
        omega
      have j := mem_other.mpr i
      have h := cell_row_on (S := S) p.rows (other_three k) (other_three k)
        (fun z m => .inl (sides z m).flip) b (mem_inter.mpr ⟨j,j⟩)
      rw [inter_self,other_three k] at h
      omega
    have t := sum_sdiff (f := fun x => if b ∈ L x then 1 else 0) (subset_univ C)
    rw [← card_filter,← card_filter,← card_filter] at t
    change (S.filter fun x => b ∈ L x).card + (C.filter fun x => b ∈ L x).card =
      (row L b).card at t
    rw [p.full_row b] at t
    omega
  by_contra! high
  have s := sum_lt_sum low ⟨a,mem_univ _,high⟩
  have total : (∑ b, (C.filter fun x => b ∈ L x).card) = ∑ x ∈ C, (L x).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [total,sum_congr (s₁ := C) rfl (fun _ i => mem_two.mp (mem_sdiff.mp i).1),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,Fintype.card_fin] at s
  change C.card = 6 at six
  omega

end Full

end Erdos151.MarkSums.HighSix
