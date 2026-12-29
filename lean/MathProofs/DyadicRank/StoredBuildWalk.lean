import MathProofs.DyadicRank.StoredBuildProject

/-! Evaluate the projections on a strip of expressions. Their sums
run over distinct neighbors, so raw list repetitions add no terms. -/
namespace DyadicRank.StoredBuild
open Finset Tape.Formula
open StoredCut (outSet inSet)
open Hier (entry)
open Route (Input)
variable {n : ℕ} {I K : Type} [CommRing K]

theorem project_eq (v : I → K) (s : Finset (Fin n)) (z u : Row n I) :
    value v (project s z u) = ∑ i ∈ s, value v (u i) * value v (z i) := by
  exact ((project_order s z u).eval v).trans (value_gather v s (fun i => node true (u i) (z i)))

theorem out_eq (v : I → K) (N : Input n) (s : Finset (Fin n)) (z : Row n I)
    (w : Col n I) (x y : Fin n) :
    entry (readCols v (sendOut N s z w)) x y =
      ∑ i ∈ s, Sparse.edge K N x i * value v (z i) * entry (readCols v w) i y := by
  induction w with
  | nil => simp [sendOut,readCols,entry]
  | cons a w ih =>
    have hs : outSet N x ∩ s = s.filter (fun i => i ∈ N x) := by
      ext i
      simp [outSet,and_comm]
    simp only [sendOut,readCols,entry,List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at ih ⊢
    rw [ih,project_eq,hs,sum_filter,sum_mul]
    refine congrArg₂ (· + ·) ?_ rfl
    refine sum_congr rfl fun i _ => ?_
    by_cases he : i ∈ N x <;> simp [Sparse.edge,he] <;> ring

theorem in_eq (v : I → K) (N : Input n) (t : Finset (Fin n)) (z : Row n I)
    (w : Col n I) (x y : Fin n) :
    entry (readCols v (sendIn N t z w)) x y =
      ∑ i ∈ t, entry (readCols v w) x i * value v (z i) * Sparse.edge K N i y := by
  induction w with
  | nil => simp [sendIn,readCols,entry]
  | cons a w ih =>
    have ht : inSet N y ∩ t = t.filter (fun i => y ∈ N i) := by
      ext i
      simp [inSet,and_comm]
    simp only [sendIn,readCols,entry,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at ih ⊢
    rw [ih,project_eq,ht,sum_filter,mul_sum]
    refine congrArg₂ (· + ·) ?_ rfl
    refine sum_congr rfl fun i _ => ?_
    by_cases he : y ∈ N i <;> simp [Sparse.edge,he] <;> ring

end DyadicRank.StoredBuild
