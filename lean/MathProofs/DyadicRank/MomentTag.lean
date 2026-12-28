import MathProofs.DyadicRank.FromLists
import Mathlib.Data.Finset.Powerset

/-! On a directed cut, select columns by running the sparse row plan
on the transpose. Two rows agreeing on those columns agree everywhere.
The projection identity certifies separation even at rank zero. -/
noncomputable section
namespace DyadicRank.MomentTag
open Finset Matrix Sparse
variable {V : Type} [DecidableEq V] [Fintype V]

def incoming (N : V → List V) (s t : Finset V) (a : t) :=
  s.filter fun x => a.val ∈ N x

theorem incoming_rank (N : V → List V) (s t : Finset V) :
    (data (incoming N s t)).rank ≤ (cut (host N) s t).rank := by
  have he : data (incoming N s t) = Pivot.rows (cut (host N) s t)ᵀ t := by
    ext a x
    by_cases hx : x ∈ s <;> by_cases ha : a.val ∈ N x <;>
      simp [data,Pivot.over,binary,incoming,Pivot.rows,cut,mask,host,
        Matrix.mul_diagonal,Matrix.diagonal_mul,a.property,hx,ha]
  rw [he]
  exact (rank_submatrix_le _ _ _).trans_eq (rank_transpose _)

theorem detect {I : Type} [DecidableEq I] [Fintype I] (R : I → Finset V) (o : Order I)
    (x y : V) (h : ∀ i ∈ (plan R o).ids, x ∈ R i ↔ y ∈ R i) (i : I) :
    x ∈ R i ↔ y ∈ R i := by
  let u := (plan R o).ids
  have he : table R u * Pivot.rows (binary R) u = (gram R u).det • binary R :=
    (Sparse.factor R o).2.2
  have hm : (table R u * Pivot.rows (binary R) u) i x =
      (table R u * Pivot.rows (binary R) u) i y := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    change table R u i j * binary R j.val x = table R u i j * binary R j.val y
    simp only [binary,of_apply,h j.val j.property]
  rw [he,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at hm
  have hb := mul_left_cancel₀ (plan_det R o) hm
  by_cases hx : x ∈ R i <;> by_cases hy : y ∈ R i <;> simp [binary,hx,hy] at hb ⊢

def selected (N : V → List V) (s t : Finset V) := (plan (incoming N s t) (listing t)).ids

theorem width (N : V → List V) (s t : Finset V) :
    (selected N s t).card ≤ (cut (host N) s t).rank :=
  (Sparse.factor (incoming N s t) (listing t)).1.trans_le (incoming_rank N s t)

def tag (N : V → List V) (s t : Finset V) (u : Finset V) :=
  (selected N s t).filter fun i => i.val ∈ u

theorem distinguish (N : V → List V) (s t : Finset V) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (h : tag N s t ((N x).toFinset ∩ t) = tag N s t ((N y).toFinset ∩ t)) :
    (N x).toFinset ∩ t = (N y).toFinset ∩ t := by
  have ha (i : t) (hi : i ∈ selected N s t) :
      x ∈ incoming N s t i ↔ y ∈ incoming N s t i := by
    have he : i ∈ tag N s t ((N x).toFinset ∩ t) ↔ i ∈ tag N s t ((N y).toFinset ∩ t) := by
      rw [h]
    simp [tag,hi,i.property] at he
    simpa [incoming,hx,hy] using he
  ext a
  by_cases ht : a ∈ t
  · simpa [incoming,hx,hy,ht] using detect (incoming N s t) (listing t) x y ha ⟨a,ht⟩
  · simp [ht]

theorem count_le (N : V → List V) (s t : Finset V) :
    (s.image (fun x => (N x).toFinset ∩ t)).card ≤ 2 ^ (cut (Sparse.host N) s t).rank := by
  calc
    _ ≤ (selected N s t).powerset.card := by
      refine card_le_card_of_injOn (tag N s t) ?_ ?_
      · exact fun u _ => mem_powerset.mpr (filter_subset _ _)
      · intro u hu v hv he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
        exact distinguish N s t hx hy he
    _ = 2 ^ (selected N s t).card := card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (width N s t)

end DyadicRank.MomentTag
