import MathProofs.DyadicRank.FlatReserveWalk

/-! Compare the handle counts first. A full directory scan is
only needed when shrinking the payload. Prices include the two
bounded comparisons on this path and the final test of the sum. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth before before_spec)
open Arena (narrow narrow_ok)
open Slab (Bank)
variable {A k m c : ℕ} {a : Pool m c} {b : Bank}

def pairWidth (x y : ℕ) := max (cursorWidth x) (cursorWidth y)

def shorter (x y : ℕ) :=
  before (narrow (pairWidth x y) x) (narrow _ y)

theorem shorter_eq (x y : ℕ) : shorter x y = (decide (x < y),pairWidth x y) := by
  have hx : x < 2^pairWidth x y := (Packed.vertex_fit x).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left (cursorWidth x) (cursorWidth y)))
  have hy : y < 2^pairWidth x y := (Packed.vertex_fit y).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right (cursorWidth x) (cursorWidth y)))
  rw [shorter,before_spec,narrow_ok _ _ hx,narrow_ok _ _ hy]

def moveGate (A k m c s d : ℕ) (b : Bank) : Bool × ℕ × ℕ :=
  let j := shorter s m
  if j.1 then (false,0,j.2) else
    let p := shorter d c
    if p.1 then
      let z := absWalk A k c b m
      let t := before (narrow (cursorWidth c) d) z.1.2
      (!t.1,z.2.1,j.2+p.2+z.2.2+t.2)
    else (true,0,j.2+p.2)

def gateBill (A m c s d : ℕ) : ℕ × ℕ :=
  let h := pairWidth s m
  let f := pairWidth d c
  if s < m then (0,h) else if d < c then
    (m*cursorWidth c,h+f+m*(A+cursorWidth c)+cursorWidth c)
  else (0,h+f)

theorem Image.moveGate_eq (h : Image k a b) (hs : stop k m c < 2^A) (s d : ℕ) :
    moveGate A k m c s d b = (decide (m ≤ s ∧ a.pos m ≤ d),gateBill A m c s d) := by
  simp only [moveGate,shorter_eq,decide_eq_true_eq,gateBill]
  by_cases hm : s < m
  · have he : ¬ (m ≤ s ∧ a.pos m ≤ d) := by omega
    simp only [ite_eq_left hm,decide_eq_false_iff_not.mpr he]
  simp only [ite_eq_right hm]
  by_cases hd : d < c
  · have hu := h.fits.bound.trans_lt (Packed.vertex_fit c)
    have hv := hd.trans (Packed.vertex_fit c)
    simp only [ite_eq_left hd,h.absWalk_eq hs le_rfl,before_spec,narrow_ok _ _ hv,narrow_ok _ _ hu]
    refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
    simp [le_of_not_gt hm]
  · have hz : m ≤ s ∧ a.pos m ≤ d := ⟨le_of_not_gt hm,h.fits.bound.trans (le_of_not_gt hd)⟩
    simp only [ite_eq_right hd,decide_eq_true_eq.mpr hz]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
