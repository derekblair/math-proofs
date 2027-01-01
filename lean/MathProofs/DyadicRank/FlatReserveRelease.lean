import MathProofs.DyadicRank.FlatReserve
import MathProofs.DyadicRank.FlatScan

/-! Return a caller-owned region only at the frontier and only if
every handle is vacant. A failed frontier check skips the scan. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth before before_spec)
open Arena (Word narrow narrow_ok)
open Slab (Bank)
variable {A k m c : ℕ} {a : Pool m c} {b : Bank}

def frontierCheck (k m c : ℕ) (top : Word A) :=
  let r := reserve A k m c
  let e := r.1.getD (narrow A 0)
  let u := before e top
  let v := before top e
  (r.1.isSome && (!u.1 && !v.1),r.2+u.2+v.2)

theorem frontierCheck_eq (k m c : ℕ) (top : Word A) :
    frontierCheck k m c top =
      (decide (stop k m c = top.val),reserveFee A k m c+A+A) := by
  by_cases hs : stop k m c < 2^A
  · have hr : reserve A k m c = (some (narrow A (stop k m c)),reserveFee A k m c) := by
      unfold stop base at hs ⊢
      rw [reserve_eq,ite_eq_left hs]
    simp only [frontierCheck,hr,Option.getD_some,before_spec,narrow_ok _ _ hs]
    refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
    have he : (¬ stop k m c < top.val ∧ ¬ top.val < stop k m c) ↔
        stop k m c = top.val := by omega
    simpa using he
  · have hr : reserve A k m c = (none,reserveFee A k m c) := by
      unfold stop base at hs
      rw [reserve_eq,ite_eq_right hs]
    have he : stop k m c ≠ top.val := fun e => hs (e.trans_lt top.isLt)
    simp [frontierCheck,hr,before_spec,he]

def giveBack (k m c : ℕ) (top : Word A) (b : Bank) : (Bool × Word A) × ℕ × ℕ :=
  let r := frontierCheck k m c top
  if r.1 then
    let t := tally k c b m
    let z := before (narrow (cursorWidth c) 0) (narrow _ t.1)
    (if z.1 then (false,top) else (true,narrow A k),t.2,r.2+z.2)
  else ((false,top),0,r.2)

theorem giveBack_miss (top : Word A) (b : Bank) (he : stop k m c ≠ top.val) :
    giveBack k m c top b = ((false,top),0,reserveFee A k m c+A+A) := by
  simp only [giveBack,frontierCheck_eq,decide_eq_true_eq,ite_eq_right he]

theorem Image.giveBack_eq (h : Image k a b) (top : Word A) (he : stop k m c = top.val) :
    giveBack k m c top b = (if a.pos m = 0 then (true,narrow A k) else (false,top),
      m*cursorWidth c,reserveFee A k m c+A+A+cursorWidth c) := by
  have hz := narrow_ok (cursorWidth c) 0 (by positivity)
  have ht := narrow_ok _ _ (h.fits.bound.trans_lt (Packed.vertex_fit c))
  simp only [giveBack,frontierCheck_eq,decide_eq_true_eq,ite_eq_left he,h.tally_eq le_rfl,
    before_spec,hz,ht]
  split_ifs <;> first | rfl | omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
