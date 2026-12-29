import MathProofs.Erdos151.RamseyLoss129
import MathProofs.Erdos151.RamseyContactLimits

/-! Keep the neighbor losses on the positive support separately.
Loss outside the support costs at least three per unit in the gain.
At a triple of degree six we retain a charge of two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Loss129
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

def positives (L : Point → Label) := supportOf fun x => extra (L x).card

def outside (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  if 0 < extra (L x).card then 0 else loss A x

theorem loss_total (h : Thin A univ 8) (m : mass A univ = 258) :
    (∑ x, loss A x) = 14 := by
  have eq := sum_congr (s₁ := univ) rfl fun x i =>
    (show loss A x + (neighborsIn A univ x).card = 8 from Nat.sub_add_cancel (h.deg i))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eq
  unfold mass at m
  omega

private theorem charges : ∀ d ≤ 8, ∀ i ≤ 4, 5 ≤ d → d+i ≤ 9 →
    (if 0 < extra i then d*(8-d) + 6*d else 0) + (8-d) +
      2*(if i = 3 then 1 else 0) + 14*(if i = 4 then 1 else 0) +
      2*(if i = 3 then d-5 else 0) + 5*(if 0 < extra i then 0 else 8-d) ≤
    50*(if 0 < extra i then 1 else 0) + 2*gain i d := by decide +kernel

theorem support_price (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x)) :
    (∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, loss A y) + 14 +
        2*(triples L).card + 14*(quads L).card + 2*(∑ x ∈ triples L, aboveFive A x) +
        5*(∑ x, outside A L x) ≤
      16 + 4*(positives L).card + 2*gains A L := by
  have each (x) (i : x ∈ (univ : Finset Point)) :
      (if 0 < extra (L x).card then ∑ y ∈ neighborsIn A univ x, loss A y else 0) + loss A x +
          2*(if (L x).card = 3 then 1 else 0) + 14*(if (L x).card = 4 then 1 else 0) +
          2*(if (L x).card = 3 then aboveFive A x else 0) + 5*outside A L x ≤
        available A x + 4*(if 0 < extra (L x).card then 1 else 0) +
          2*gain (L x).card (neighborsIn A univ x).card := by
    have lo := min_five h.thin x
    have cap := h.degree x
    have cost := charges _ (h.thin.deg i) (L x).card (by omega) lo cap
    have eq := (need h.thin m cuts x).2
    have same : loss A x = 8 - (neighborsIn A univ x).card := rfl
    rw [same] at eq
    unfold outside aboveFive
    rw [same]
    by_cases pos : 0 < extra (L x).card
    · simp only [if_pos pos] at cost ⊢
      omega
    simp only [if_neg pos] at cost ⊢
    omega
  have all := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,← sum_filter,sum_const,
    smul_eq_mul,mul_one,loss_total h.thin m,total h.thin m cuts] at all
  exact all

theorem weighted_split (h : Rows A L) :
    weighted A (fun y => extra (L y).card) ≤
      (∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, extra (L y).card) +
        links A (triples L) (positives L) + mass A (triples L) + 10*(quads L).card := by
  let z := fun x => ∑ y ∈ neighborsIn A univ x, extra (L y).card
  have triple (x) (three : (L x).card = 3) :
      z x ≤ (neighborsIn A (positives L) x).card + (neighborsIn A (triples L) x).card := by
    have each (y) (i : y ∈ neighborsIn A univ x) :
        extra (L y).card ≤ (if y ∈ positives L then 1 else 0) +
          (if y ∈ triples L then 1 else 0) := by
      have cap : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
      rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp i).2),three] at cap
      simp only [positives,supportOf,mem_filter,mem_univ,true_and,mem_triple,extra]
      split_ifs <;> omega
    have all := sum_le_sum each
    rw [sum_add_distrib,restrict_count,restrict_count] at all
    exact all
  have quad (x) (four : (L x).card = 4) : z x ≤ 5 := by
    have q : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
    have bound := sum_le_sum (s := neighborsIn A univ x) fun y i =>
      (show extra (L y).card ≤ 1 by have := quad_neighbor h q i; unfold extra; omega)
    rw [sum_const,smul_eq_mul,quad_degree h q,mul_one] at bound
    exact bound
  have each (x) (_ : x ∈ (univ : Finset Point)) :
      extra (L x).card * z x ≤ (if 0 < extra (L x).card then z x else 0) +
        (if (L x).card = 3 then (neighborsIn A (positives L) x).card else 0) +
        (if (L x).card = 3 then (neighborsIn A (triples L) x).card else 0) +
        10*(if (L x).card = 4 then 1 else 0) := by
    have := min_five h.thin x
    have := h.degree x
    rcases (show extra (L x).card = 0 ∨ extra (L x).card = 1 ∨
        (L x).card = 3 ∨ (L x).card = 4 by unfold extra; omega) with e|e|e|e
    · rw [e]
      omega
    · rw [e,if_pos (by decide : 0 < 1)]
      omega
    · have := triple x e
      simp only [e,show extra 3 = 2 by decide,if_pos (by decide : 0 < 2),
        if_pos (show 3 = 3 from rfl)]
      omega
    have := quad x e
    simp only [e,show extra 4 = 3 by decide,if_pos (by decide : 0 < 3),
      if_pos (show 4 = 4 from rfl)]
    omega
  have all := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,← sum_filter,sum_const,
    smul_eq_mul,mul_one] at all
  simp only [weighted,← mul_sum]
  exact all

end Erdos151.MarkSums.Loss129
