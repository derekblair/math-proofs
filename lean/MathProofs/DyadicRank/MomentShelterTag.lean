import MathProofs.DyadicRank.MomentTraceCuts

/-! Reserve the empty tag even when no row of the rectangle is blank.
The selected columns detect a nonzero trace by the projection identity. -/
noncomputable section
namespace DyadicRank.MomentShelter
open Finset Matrix Sparse
open MomentTag (incoming selected tag distinguish)
variable {V : Type} [DecidableEq V] [Fintype V]

theorem detects_zero {I : Type} [DecidableEq I] [Fintype I]
    (R : I → Finset V) (o : Order I) (x : V)
    (h : ∀ j ∈ (plan R o).ids, x ∉ R j) (i : I) : x ∉ R i := by
  let u := (plan R o).ids
  have he : table R u * Pivot.rows (binary R) u = (gram R u).det • binary R :=
    (Sparse.factor R o).2.2
  have hm : (table R u * Pivot.rows (binary R) u) i x = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    change table R u i j * binary R j.val x = 0
    simp [binary,h j.val j.property]
  rw [he,Matrix.smul_apply,smul_eq_mul] at hm
  intro hx
  apply plan_det R o
  simpa only [binary,of_apply,ite_eq_left hx,mul_one] using hm

theorem tag_ne (N : V → List V) (s t : Finset V) {u : Finset V}
    (h : u ∈ (MomentTrace.rows N s t).erase ∅) : tag N s t u ≠ ∅ := by
  obtain ⟨hn,hu⟩ := mem_erase.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  intro he
  refine detects_zero (incoming N s t) (listing t) x ?_ ⟨y,hb⟩
    (mem_filter.mpr ⟨hx,List.mem_toFinset.mp ha⟩)
  intro i hi hi'
  have ht : i ∈ tag N s t ((N x).toFinset ∩ t) :=
    mem_filter.mpr ⟨hi,mem_inter.mpr ⟨List.mem_toFinset.mpr (mem_filter.mp hi').2,i.property⟩⟩
  rw [he] at ht
  exact notMem_empty _ ht

theorem nonblank_le (N : V → List V) (s t : Finset V) {r : ℕ}
    (hr : (cut (host N) s t).rank ≤ r) : ((MomentTrace.rows N s t).erase ∅).card ≤ 2^r-1 := by
  calc
    _ ≤ ((selected N s t).powerset.erase ∅).card := by
      refine card_le_card_of_injOn (tag N s t) ?_ ?_
      · exact fun _ h => mem_erase.mpr ⟨tag_ne N s t h,mem_powerset.mpr (filter_subset _ _)⟩
      · intro u hu v hv he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
        obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_erase.mp hv).2
        exact distinguish N s t hx hy he
    _ = 2^(selected N s t).card-1 := by
      rw [card_erase_of_mem (mem_powerset.mpr (empty_subset (selected N s t))),card_powerset]
    _ ≤ _ := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
      ((MomentTag.width N s t).trans hr)) 1

end DyadicRank.MomentShelter
