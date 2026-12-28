import MathProofs.Erdos151.RamseyOppositeCount

/-! A repeated exceptional double adds at most one place to each
of its two rows. At 42 incidences the crossing labels must
therefore use all three marks opposite the isolated triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix

private theorem exception_row (h : Rows A L) {S : Finset Point} {D : Label}
    (small : D.card ≤ 2) (k : K.card = 3)
    (ok : ∀ x ∈ S, OnSide (L x) K ∨ L x ⊆ D) (a : Fin 6) (i : a ∈ K) :
    (S.filter fun x => a ∈ L x).card ≤ 6 + (if a ∈ D then 1 else 0) := by
  let R := S.filter fun x => a ∈ L x
  have sub : R ⊆ row L a := filter_subset_filter _ (subset_univ S)
  have cap := h.marks R ((h.row_ind a).subset sub)
  have labels (b) (j : b ∈ R.biUnion L) : b ∈ K ∨ (a ∈ D ∧ b ∈ D) := by
    obtain ⟨x,m,n⟩ := mem_biUnion.mp j
    obtain ⟨s,t⟩ := mem_filter.mp m
    rcases ok x s with u|u
    · exact .inl ((Or.resolve_right u fun v => mem_other.mp (v t) i) n)
    exact .inr ⟨u t,u n⟩
  change R.card ≤ _
  split
  next m =>
    have inc : R.biUnion L ⊆ K ∪ D := fun b j => mem_union.mpr ((labels b j).imp_right And.right)
    have := card_le_card inc
    have := card_union_add_card_inter K D
    have := card_pos.mpr (show (K ∩ D).Nonempty from ⟨a,mem_inter.mpr ⟨i,m⟩⟩)
    omega
  next m =>
    have := card_le_card (show R.biUnion L ⊆ K from fun b j =>
      (labels b j).resolve_right fun v => m v.1)
    omega

theorem exception_bound (h : Rows A L) {S : Finset Point} {D : Label}
    (small : D.card ≤ 2) (k : K.card = 3)
    (ok : ∀ x ∈ S, OnSide (L x) K ∨ L x ⊆ D) : (∑ x ∈ S, (L x).card) ≤ 38 := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      (S.filter fun x => a ∈ L x).card ≤ 6 + (if a ∈ D then 1 else 0) := by
    by_cases i : a ∈ K
    · exact exception_row h small k ok a i
    exact exception_row h small (other_three k) (fun x j => (ok x j).imp_left OnSide.flip)
      a (mem_other.mpr i)
  have total := sum_le_sum each
  have eq : (∑ a, (S.filter fun z => a ∈ L z).card) = ∑ z ∈ S, (L z).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [eq,sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  omega

theorem crossing_marks (p : Five A L) (k : K.card = 3) {z : Point} (t : z ∈ triples L)
    (inc : crossing L K ⊆ neighborsIn A univ z)
    (side : ∀ x ∉ insert z (crossing L K), OnSide (L x) K)
    (high : 42 ≤ ∑ x, (L x).card) : (crossing L K).biUnion L = other (L z) := by
  apply eq_of_subset_of_card_le
  · intro a i
    obtain ⟨x,m,n⟩ := mem_biUnion.mp i
    exact near_triple p.rows (mem_neighbors.mp (inc m)).2 n
  rw [other_three (mem_triple.mp t)]
  by_contra! low
  have cap := exception_bound (S := univ.erase z) p.rows (show
      ((crossing L K).biUnion L).card ≤ 2 by omega) k (by
    intro x i
    by_cases m : x ∈ crossing L K
    · exact .inr fun _ j => mem_biUnion.mpr ⟨x,m,j⟩
    exact .inl (side x (by rw [mem_insert]; exact not_or.mpr ⟨(mem_erase.mp i).1,m⟩)))
  have total := sum_erase_add univ (fun x => (L x).card) (mem_univ z)
  rw [mem_triple.mp t] at total
  omega

end Erdos151.MarkSums.WalkDeficit.Five
