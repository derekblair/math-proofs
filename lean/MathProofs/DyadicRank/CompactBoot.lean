import MathProofs.DyadicRank.CompactLayout

/-! Both arrays are produced by the checked zero fill. In particular
the layout permits a zero-bit directory when the capacity is zero. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Cache.Slots.Deferred (cursorWidth)
open Arena (narrow)
open Radix.PrimeTape (concatWord)

def boot (m c : ℕ) : Pool m c × ℕ :=
  let t := Slab.blank (m*cursorWidth c)
  let d := Slab.blank c
  (⟨t.1,d.1⟩,t.2+d.2)

theorem zero_load (w k z : ℕ) (h : k+w ≤ z) :
    (Slab.load w k (Array.replicate z (narrow 1 0))).val = 0 := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    let a := Array.replicate z (narrow 1 0)
    have he : a[k]? = some (narrow 1 0) := by
      simp [a,Array.getElem?_replicate,show k < z by omega]
    have hr : (Slab.load w (k+1) a).val = 0 := ih (k+1) (by omega)
    change (concatWord (Slab.load w (k+1) a) (a[k]?.getD (narrow 1 0))).val = 0
    rw [he,Option.getD_some,concatWord,hr,mul_zero,add_zero]
    simp [narrow]

theorem boot_spec (m c : ℕ) :
    let a := (boot m c).1
    a.Fits ∧ a.pos m = 0 ∧ (∀ i < m, a.len i = 0) ∧
    (boot m c).2 = fillFee (cursorWidth (m*cursorWidth c)) 1 (m*cursorWidth c) +
      fillFee (cursorWidth c) 1 c := by
  let a := (boot m c).1
  have hl : ∀ i < m, a.len i = 0 := by
    intro i hi
    change (Slab.load (cursorWidth c) (i*cursorWidth c) (Slab.blank (m*cursorWidth c)).1).val = 0
    rw [Slab.blank_eq]
    exact zero_load _ _ _ (cell_end _ hi)
  have hp : ∀ k ≤ m, a.pos k = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Pool.pos,ih (by omega),hl k hk,add_zero]
  have hz := hp m le_rfl
  refine ⟨⟨?_,?_,hz.trans_le (Nat.zero_le _)⟩,hz,hl,?_⟩
  · simp [boot,Slab.blank_eq]
  · simp [boot,Slab.blank_eq]
  · have hfee (z : ℕ) : (Slab.blank z).2 = fillFee (cursorWidth z) 1 z :=
      congrArg Prod.snd (fill_eq (narrow 1 0) (cursorWidth z) 1 z (Packed.vertex_fit z))
    exact congrArg₂ Nat.add (hfee (m*cursorWidth c)) (hfee c)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
