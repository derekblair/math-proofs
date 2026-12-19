import MathProofs.PrescribedCDC.Tail
import MathProofs.PrescribedCDC.TailChunk
import MathProofs.PrescribedCDC.TailIndex

/-!
# Fields of register rows

A row of the register at a live position is described by its 352-bit
field: the low 256 bits are its points by index, and three bits per mask
give its bounds. Every live position without a complete line is thin.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset

theorem blocks_eq : blocks = data := rfl

theorem field_testBit {q i : ℕ} (hq : Packed.active.testBit q = true) (hi : i < 352) :
    (field q).testBit i = (Packed.raw i).testBit q := by
  rw [field_eq, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Packed.raw_slot hq hi,
    blocks_eq]

theorem point_bit {a : Row} {q : ℕ} (h : Packed.Field a q) (p : Point) :
    (field q).testBit (index p) = decide (p ∈ a.points) := by
  rw [field_testBit h.present (by have := index_lt p; omega), h.points]
  simp [Packed.profile]

theorem cap_bits {a : Row} {q : ℕ} (h : Packed.Field a q) (s : Mask) :
    capBits (field q >>> 256) (mask s) = a.cap s := by
  unfold capBits
  have hm := Packed.mask_bound s
  apply Nat.eq_of_testBit_eq
  intro k
  rw [show (8:ℕ) = 2 ^ 3 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight]
  by_cases hk : k < 3
  · rw [decide_eq_true hk, Bool.true_and, field_testBit h.present (by omega),
      show 256 + (3 * mask s + k) = 256 + 3 * mask s + k by omega, h.digit s k hk]
  · rw [decide_eq_false hk, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h.cost s)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)))).symm

theorem card_points {a : Row} {q : ℕ} (h : Packed.Field a q) :
    a.points.card = ∑ z ∈ range 256, ((field q).testBit z).toNat := by
  have hpts : a.points = univ.filter (fun p => (field q).testBit (index p) = true) := by
    ext p
    simp [point_bit h]
  have himg : (univ.filter (fun p => (field q).testBit (index p) = true)).image index =
      (range 256).filter (fun z => (field q).testBit z = true) := by
    ext z
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨index_lt p, hp⟩
    · rintro ⟨hz, hb⟩
      obtain ⟨p, rfl⟩ := index_onto hz
      exact ⟨p, hb, rfl⟩
  rw [hpts, ← card_image_of_injective _ (fun p q h => index_inj h), himg, card_filter]
  refine sum_congr rfl (fun z _ => ?_)
  cases (field q).testBit z <;> rfl

/-! ## Sizes -/

theorem valR_eq (ps : List ℕ) (b : ℕ) : valR ps b = val ps b := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change Nat.add (Nat.land (Nat.shiftRight p b) 1) (Nat.mul 2 (valR ps b)) =
      (p.testBit b).toNat + 2 * val ps b
    rw [ih, Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]
    change ((p >>> b) &&& 1) + 2 * val ps b = _
    rw [Nat.and_one_is_mod]

theorem colAt_point {z : ℕ} (hz : z < 256) : colAt z = Grid.at pointCols z := by
  unfold colAt
  have h : Nat.ble 256 z = false := by
    cases hb : Nat.ble 256 z
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
  rw [h]

theorem colAt_cap (j : ℕ) : colAt (256 + j) = capCols.getD j 0 := by
  unfold colAt
  rw [Nat.ble_eq_true_of_le (by omega : 256 ≤ 256 + j)]
  change nth 0 (256 + j - 256) capCols = _
  rw [nth_eq, show 256 + j - 256 = j by omega]

theorem Facts.size_eq (F : Facts) {t : ℕ} (ht : t < thin.length) {a : Row}
    (h : Packed.Field a (thin.getD t 0)) : size t = a.points.card := by
  rw [card_points h]
  unfold size sizePlanes
  rw [valR_eq, Grid.val_count]
  refine sum_congr rfl (fun z hz => ?_)
  have hz' := mem_range.mp hz
  rw [← Grid.at_eq _ hz', ← colAt_point hz', F.colAt_testBit (by omega) ht]

/-! ## Thin positions -/

/-- The set of thin positions as one number. -/
noncomputable def thinMask : ℕ := thin.foldr (fun q acc => acc ||| 1 <<< q) 0

/-- Every live position has a complete line or is thin. -/
def ThinCovers : Prop := Packed.active &&& (Packed.richBits ||| thinMask) = Packed.active

theorem foldr_shift_testBit (l : List ℕ) (x : ℕ) :
    (l.foldr (fun q acc => acc ||| 1 <<< q) 0).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun e => Or.inl e.symm), fun h => h.elim (fun e => Or.inr e.symm) Or.inl⟩

set_option maxRecDepth 8192 in
theorem thin_covers : ThinCovers := by
  unfold ThinCovers
  decide +kernel

theorem thin_of_field {a : Row} {q : ℕ} (h : Packed.Field a q) (hr : ¬ a.Rich) :
    ∃ t < thin.length, thin.getD t 0 = q := by
  have hit := congrArg (fun n => n.testBit q) thin_covers
  simp only [Nat.testBit_and, Nat.testBit_or, h.present, Bool.true_and] at hit
  have nr : Packed.richBits.testBit q = false := Bool.eq_false_iff.mpr (mt (Packed.rich_of_bit h) hr)
  rw [nr, Bool.false_or] at hit
  obtain ⟨t, ht, e⟩ := List.getElem_of_mem ((foldr_shift_testBit thin q).mp hit)
  exact ⟨t, ht, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, e]⟩

end MarkedTreeCut.FivePalette.Register.Tail
