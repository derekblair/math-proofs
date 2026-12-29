import MathProofs.DyadicRank.StoredBuildPass

/-! The inherited list represents exactly the middle vertices
outside the current interval. For a child, add the opposite shore. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape.Formula
open Hier (entry)
open Route (Input)
variable {I K : Type} [CommRing K] {n k : ℕ} {N : Input n} {v : I → K}
  {s t : Finset (Fin n)} {C : Carry n I} {w : Col n I}

theorem split_walk (N : Input n) (z : Fin n → K) (x y : Fin n) (hj : Disjoint s t) :
    walk N univ z x y = walk N (s ∪ t)ᶜ z x y + walk N s z x y + walk N t z x y := by
  unfold walk
  rw [← sum_add_sum_compl (s ∪ t),sum_union hj]
  abel

theorem tail_walk (N : Input n) (z : Fin n → K) (x y : Fin n) (hj : Disjoint s t) :
    walk N sᶜ z x y = walk N (s ∪ t)ᶜ z x y + walk N t z x y := by
  have h : walk N univ z x y = walk N s z x y + walk N sᶜ z x y := by
    unfold walk
    exact (sum_add_sum_compl s _).symm
  rw [split_walk N z x y hj] at h
  apply add_left_cancel (a := walk N s z x y)
  rw [← h]
  abel

theorem Accurate.project_in (ha : Accurate N v s t w) (z : Row n I)
    {x : Fin n} (hx : x ∈ s) (y : Fin n) :
    entry (readCols v (sendIn N t z w)) x y = walk N t (fun i => value v (z i)) x y := by
  rw [in_eq,walk]
  exact sum_congr rfl fun i hi => by rw [ha x hx i hi]

theorem Outside.descend (h : Outside N v (s ∪ t) k C) (hj : Disjoint s t)
    (ha : Accurate N v s t w) : Outside N v s (k+w.length) (child N t C w) := by
  intro z
  obtain ⟨hl,he⟩ := h z
  constructor
  · simp only [child,List.length_append,sendIn,List.length_map]
    exact Nat.add_le_add_right hl _
  intro x hx y hy
  rw [child,read_append,he x (mem_union_left _ hx) y (mem_union_left _ hy),
    ha.project_in z hx y,tail_walk N _ x y hj]

theorem Outside.across (h : Outside N v (s ∪ t) k C) (hj : Disjoint s t)
    (ha : Accurate N v s t w) (z : Row n I) {x y : Fin n} (hx : x ∈ s) (hy : y ∈ t) :
    entry (readCols v (full N s t C w z)) x y =
      walk N univ (fun i => value v (z i)) x y := by
  have ho : entry (readCols v (sendOut N s z w)) x y =
      walk N s (fun i => value v (z i)) x y := by
    rw [out_eq,walk]
    exact sum_congr rfl fun i hi => by rw [ha i hi y hy]
  rw [full,read_append,read_append,(h z).2 x (mem_union_left _ hx) y (mem_union_right _ hy),
    ho,ha.project_in z hx y,split_walk N _ x y hj]

end DyadicRank.StoredBuild
