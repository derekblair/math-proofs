import MathProofs.Erdos151.RamseySideCharge
import MathProofs.Erdos151.RamseyLowPairs

/-! A vertex meeting both sides of a complementary block witnesses
a nonedge between the two sides. Each such nonedge can pay for at
most two vertices, even when all the witnesses are blank. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

def bridges (A : SimpleGraph Point) (U V : Finset Point) :=
  U.biUnion fun x => V.biUnion fun y => label A univ x y

theorem bridge_bound (h : Thin A univ 8) {U V : Finset Point} (dis : Disjoint U V)
    (left : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 6)
    (right : ∀ y ∈ V, (neighborsIn A univ y).card ≤ 6) :
    (bridges A U V).card + 2*links A U V ≤ U.card * (V.card * 2) := by
  have each (x) (i : x ∈ U) :
      (V.biUnion fun y => label A univ x y).card + 2*(neighborsIn A V x).card ≤ V.card * 2 := by
    have pair (y) (j : y ∈ V) :
        (label A univ x y).card + 2*(if A.Adj x y then 1 else 0) ≤ 2 := by
      split
      next e =>
        have empty : label A univ x y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a t
          obtain ⟨u,v,w⟩ := mem_label.mp t
          exact h.tf (mem_univ _) (mem_univ _) u e v w
        rw [empty,card_empty] <;> decide
      have ne : x ≠ y := fun eq => disjoint_left.mp dis i (eq.symm ▸ j)
      have := LowPairs.common h ne (left x i) (right y j) (by decide)
      omega
    have t := sum_le_sum pair
    rw [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at t
    have cover : (V.biUnion fun y => label A univ x y).card ≤
        ∑ y ∈ V, (label A univ x y).card := card_biUnion_le
    exact (Nat.add_le_add_right cover _).trans t
  have t := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at t
  have cover : (bridges A U V).card ≤
      ∑ x ∈ U, (V.biUnion fun y => label A univ x y).card := card_biUnion_le
  exact (Nat.add_le_add_right cover _).trans t

theorem block_bridges (h : Rows A L) (k : K.card = 3) :
    (bridges A (cls L K) (cls L (other K))).card + mass A (block L K) ≤
      (cls L K).card * ((cls L (other K)).card * 2) := by
  have dis : Disjoint (cls L K) (cls L (other K)) := by
    apply cls_disjoint
    intro eq
    have t : (0 : Fin 6) ∈ K ↔ (0 : Fin 6) ∈ other K := by rw [← eq]
    rw [mem_other] at t
    tauto
  have low {J : Label} (j : J.card = 3) (x) (i : x ∈ cls L J) :
      (neighborsIn A univ x).card ≤ 6 := by
    have t := h.degree x
    rw [mem_cls.mp i,j] at t
    omega
  have zero {J : Label} (j : J.card = 3) : mass A (cls L J) = 0 := by
    obtain ⟨a,i⟩ := card_pos.mp (show 0 < J.card by omega)
    exact links_independent ((h.row_ind a).subset (by
      intro x u
      exact mem_filter.mpr ⟨mem_univ _,by rw [mem_cls.mp u]; exact i⟩))
  rw [block,links_join dis,zero k,zero (other_three k),zero_add,zero_add]
  exact bridge_bound h.thin dis (low k) (low (other_three k))

end Erdos151.MarkSums.TripleBlocks
