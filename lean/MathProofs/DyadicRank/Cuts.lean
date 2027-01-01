import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Rational path kernels and directed cuts. All matrices use the original
vertex type. A cut has zero rows and columns outside its two shores. -/
noncomputable section
namespace DyadicRank

open Finset Matrix

abbrev Mat (V : Type) := Matrix V V ℚ

variable {V : Type} [Fintype V] [DecidableEq V]

def path (A : Mat V) : List (V → ℚ) → Mat V
  | [] => A
  | w :: ws => A * diagonal w * path A ws

theorem path_step (A : Mat V) (w : V → ℚ) (ws : List (V → ℚ)) (x y : V) :
    path A (w :: ws) x y = ∑ v, (A x v * w v) * path A ws v y := by
  rw [path, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

def mask (s : Finset V) : Mat V := diagonal (fun i => if i ∈ s then 1 else 0)

def cut (A : Mat V) (s t : Finset V) : Mat V := mask s * A * mask t

theorem cut_apply (A : Mat V) {s t : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ t) :
    cut A s t x y = A x y := by
  simp [cut, mask, Matrix.mul_diagonal, Matrix.diagonal_mul, hx, hy]

omit [Fintype V] in
private theorem select_sum (s : Finset V) (x : V) (f : V → ℚ) :
    (∑ i : s, (if x = i.val then (1 : ℚ) else 0) * f i.val) =
    (if x ∈ s then (1 : ℚ) else 0) * f x := by
  by_cases hx : x ∈ s
  · rw [sum_eq_single_of_mem (⟨x,hx⟩ : s) (mem_univ _)]
    · simp [hx]
    · intro i _ hi
      have hne : x ≠ i.val := fun he => hi (Subtype.ext he.symm)
      simp [hne]
  · rw [sum_eq_zero]
    · simp [hx]
    · intro i _
      have hne : x ≠ i.val := fun he => hx (he.symm ▸ i.property)
      simp [hne]

/-- Zero extension preserves the rank of the actual rectangular submatrix,
including empty shores. -/
theorem rank_cut (A : Mat V) (s t : Finset V) :
    (cut A s t).rank =
    (A.submatrix (fun i : s => i.val) (fun j : t => j.val)).rank := by
  let P := fun (s : Finset V) => Matrix.of fun (x : V) (i : s) =>
    if x = i.val then (1 : ℚ) else 0
  let B := A.submatrix (fun i : s => i.val) (fun j : t => j.val)
  apply le_antisymm
  · have he : cut A s t = P s * B * (P t)ᵀ := by
      ext x y
      rw [cut, mask, mask, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
      simp only [P, B, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply]
      simp_rw [fun j : t => select_sum s x (fun i => A i j.val)]
      rw [mul_comm _ (if y ∈ t then (1 : ℚ) else 0), ← select_sum t y
        (fun j => (if x ∈ s then (1 : ℚ) else 0) * A x j)]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [he]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have he : B = (cut A s t).submatrix (fun i : s => i.val) (fun j : t => j.val) := by
      ext i j
      exact (cut_apply _ i.property j.property).symm
    change B.rank ≤ _
    rw [he]
    exact rank_submatrix_le _ _ _

omit [Fintype V] in
private theorem masks_add {s t : Finset V} (hd : Disjoint s t) :
    mask s + mask t = mask (s ∪ t) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp [mask, hi, disjoint_left.mp hd hi]
    · simp [mask, hi]
  · simp [mask, hij]

private theorem mask_subset {s t : Finset V} (h : s ⊆ t) :
    mask s * mask t = mask s := by
  ext i j
  by_cases hi : i ∈ s
  · by_cases hij : i = j
    · subst j
      simp [mask, hi, h hi]
    · simp [mask, hij]
  · simp [mask, hi, Matrix.diagonal_apply]

private theorem mask_split (s : Finset V) : mask s + mask sᶜ = 1 := by
  rw [masks_add disjoint_compl_right, Finset.union_compl]
  simp [mask]

private theorem mask_comm (s : Finset V) (w : V → ℚ) :
    mask s * diagonal w = diagonal w * mask s := by
  simp only [mask, diagonal_mul_diagonal]
  simp [mul_comm]

omit [DecidableEq V] in
theorem rank_subadd (A B : Mat V) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

def outgoing (A : Mat V) (s : Finset V) := (cut A s sᶜ).rank

theorem outgoing_child (A : Mat V) {s t : Finset V} (hd : Disjoint s t) :
    outgoing A s ≤ (cut A s t).rank + outgoing A (s ∪ t) := by
  have ht : Disjoint t (s ∪ t)ᶜ :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_right _ h)
  have he : t ∪ (s ∪ t)ᶜ = sᶜ := by
    ext i
    by_cases h : i ∈ s
    · simp [h, disjoint_left.mp hd h]
    · simp [h, Classical.em]
  have hsplit : cut A s sᶜ = cut A s t + mask s * cut A (s ∪ t) (s ∪ t)ᶜ := by
    have hh : mask sᶜ = mask t + mask (s ∪ t)ᶜ := (masks_add ht).trans (congrArg mask he) |>.symm
    unfold cut
    rw [hh, mul_add]
    have hi : mask s * mask (s ∪ t) = mask s := mask_subset (by exact subset_union_left)
    simp only [← mul_assoc, hi]
  unfold outgoing
  rw [hsplit]
  exact (rank_subadd _ _).trans (Nat.add_le_add_left (rank_mul_le_right _ _) _)

/-- A product crosses a cut on the first or the second factor. -/
theorem outgoing_product (A B : Mat V) (s : Finset V) :
    outgoing (A * B) s ≤ outgoing A s + outgoing B s := by
  have he : cut (A * B) s sᶜ =
      cut A s sᶜ * (B * mask sᶜ) + (mask s * A) * cut B s sᶜ := by
    unfold cut
    simp only [mul_assoc]
    rw [add_comm, ← mul_add, ← mul_add, ← add_mul, mask_split, one_mul]
  unfold outgoing
  rw [he]
  exact (rank_subadd _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

theorem outgoing_scale (A : Mat V) (w : V → ℚ) (s : Finset V) :
    outgoing (A * diagonal w) s ≤ outgoing A s := by
  have h : cut (A * diagonal w) s sᶜ = cut A s sᶜ * diagonal w := by
    simp only [cut, mul_assoc, mask_comm]
  unfold outgoing
  rw [h]
  exact rank_mul_le_left _ _

theorem outgoing_path (A : Mat V) (ws : List (V → ℚ)) (s : Finset V) :
    outgoing (path A ws) s ≤ (ws.length + 1) * outgoing A s := by
  induction ws with
  | nil => simp [path]
  | cons w ws ih =>
    rw [path, List.length_cons, Nat.succ_mul, add_comm _ (outgoing A s)]
    exact (outgoing_product _ _ _).trans (Nat.add_le_add (outgoing_scale A w s) ih)

theorem rank_sibling (A : Mat V) {s t : Finset V} (hd : Disjoint s t) :
    (cut A s t).rank ≤ outgoing A s := by
  have h : t ⊆ sᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp hd.symm hi)
  have e : cut A s t = cut A s sᶜ * mask t := by
    have h' : mask sᶜ * mask t = mask t := by
      rw [mask, mask, diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i ∈ t
      · simp only [hi, h hi, ite_true, mul_one]
      · simp [hi]
    simp only [cut, mul_assoc, h']
  rw [e]
  exact rank_mul_le_left _ _

end DyadicRank
