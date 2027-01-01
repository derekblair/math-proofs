import MathProofs.DyadicRank.CompactCursor
import MathProofs.DyadicRank.CompactClaim

/-! Given a word-sized request, retain the high bit of the proposed
total for the capacity comparison. A too-wide request cannot fit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Cache.Slots.Deferred (cursorWidth before before_spec)
open Arena (Word narrow narrow_ok)
variable {m c D : ℕ} {a : Pool m c}

def within (cap used w : Word D) :=
  let s := Bits.adc D used.val w.val 0
  let z := before (narrow (D+1) cap.val) (narrow (D+1) s.1)
  (!z.1,s.2+z.2)

theorem within_eq (cap used w : Word D) :
    within cap used w = (decide (used.val+w.val ≤ cap.val),D+(D+1)) := by
  have hu := used.isLt
  have hw := w.isLt
  have hc := cap.isLt
  have hs : used.val+w.val < 2^(D+1) := by rw [pow_succ]; omega
  have ht : cap.val < 2^(D+1) := by rw [pow_succ]; omega
  simp only [within,Bits.adc_spec D _ _ 0 hu hw (by decide),Nat.add_zero,before_spec,
    narrow_ok _ _ hs,narrow_ok _ _ ht]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp

def gateColumns (m c : ℕ) :=
  let d := cursorWidth c
  m*(port m c+d) + d + cursorWidth m + (d+(d+1))

def Pool.checked (a : Pool m c) (w : Word (cursorWidth c)) : (Bool × ℕ) × ℕ :=
  let j := search a m 0
  let t := a.walk m
  let nz := before (narrow _ 0) w
  let free := before (narrow (cursorWidth m) j.1) (narrow _ m)
  let ok := within (narrow _ c) t.1.2 w
  ((nz.1 && (free.1 && ok.1),j.2+t.2.1),t.2.2+nz.2+free.2+ok.2)

theorem checked_eq (h : a.Fits) (w : Word (cursorWidth c)) :
    a.checked w = (a.gate w.val,gateColumns m c) := by
  have hi := (gap_spec a).1.trans_lt (Packed.vertex_fit m)
  have hs := h.bound.trans_lt (Packed.vertex_fit c)
  have hz := narrow_ok (cursorWidth c) 0 (by positivity)
  simp only [Pool.checked,(gap_spec a).2.2.2,walk_eq h le_rfl,before_spec,within_eq,
    narrow_ok _ _ hi,narrow_ok _ _ hs,hz,narrow_ok _ _ (Packed.vertex_fit m),
    narrow_ok _ _ (Packed.vertex_fit c),gate_eq,Pool.Room,Pool.scanCost,gateColumns]
  refine Prod.ext (Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl) rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq]

theorem oversize (a : Pool m c) {w : ℕ} (hw : 2^cursorWidth c ≤ w) :
    a.gate w = (false,a.scanCost) := by
  have hc := Packed.vertex_fit c
  have hr : ¬ a.Room w := by
    intro h
    have hu := h.2.2
    omega
  rw [gate_eq,decide_eq_false_iff_not.mpr hr]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
