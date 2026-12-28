import MathProofs.DyadicRank.StoredCutHost

/-! Only walks through the complement are inherited. Each step down
adds the rank in the direction leaving the chosen child. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
variable {I K : Type} [CommRing K] {n b h r k : ℕ}
variable {N : Fin n → List (Fin n)} {s t : Finset (Fin n)} {z : Fin n → Scalar I K}

theorem split_walk (N : Fin n → List (Fin n)) (z : Fin n → Scalar I K) (hj : Disjoint s t) :
    walk N univ z = walk N (s ∪ t)ᶜ z + walk N s z + walk N t z := by
  funext x y
  simp only [walk,Pi.add_apply]
  rw [← sum_add_sum_compl (s ∪ t),sum_union hj]
  abel

theorem tail_walk (N : Fin n → List (Fin n)) (z : Fin n → Scalar I K) (hj : Disjoint s t) :
    walk N sᶜ z = walk N (s ∪ t)ᶜ z + walk N t z := by
  funext x y
  have he : walk N univ z x y = walk N s z x y + walk N sᶜ z x y := by
    unfold walk
    exact (sum_add_sum_compl s _).symm
  rw [split_walk N z hj] at he
  simp only [Pi.add_apply] at he ⊢
  apply add_left_cancel (a := walk N s z x y)
  rw [← he]
  abel

def Outside (N : Fin n → List (Fin n)) (b h k : ℕ) (s : Finset (Fin n))
    (zs : List (Fin n → Scalar I K)) :=
  ∀ z ∈ zs, Low s s (price N b h) k (walk N sᶜ z)

variable {zs : List (Fin n → Scalar I K)}

theorem descend (hj : Disjoint s t) (ha : Low s t (fun _ => b) r (Sparse.edge (Scalar I K) N))
    (hz : ∀ z ∈ zs, ∀ x, Can ∅ h (z x)) (ho : Outside N b h k (s ∪ t) zs) :
    Outside N b h (k+r) s zs := by
  intro z hm
  rw [tail_walk N z hj]
  exact ((ho z hm).restrict subset_union_left subset_union_left).add
    (target_part ha (hz z hm) s)

theorem across (hj : Disjoint s t) (ha : Low s t (fun _ => b) r (Sparse.edge (Scalar I K) N))
    (hz : ∀ z ∈ zs, ∀ x, Can ∅ h (z x)) (ho : Outside N b h k (s ∪ t) zs) :
    ∀ z ∈ zs, Low s t (price N b h) (k+r+r) (walk N univ z) := by
  intro z hm
  rw [split_walk N z hj]
  exact (((ho z hm).restrict subset_union_left subset_union_right).add
    (source_part ha (hz z hm))).add (target_part ha (hz z hm) t)

theorem top (N : Fin n → List (Fin n)) (b h : ℕ) (zs : List (Fin n → Scalar I K)) :
    Outside N b h 0 univ zs := by
  intro z _
  refine (Low.blank _ _ _).congr ?_
  intro x _ y _
  simp [walk]

end DyadicRank.StoredCut
