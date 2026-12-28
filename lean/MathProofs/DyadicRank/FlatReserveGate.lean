import MathProofs.DyadicRank.FlatReserveSearch
import MathProofs.DyadicRank.FlatClaim

/-! Preflight on the shared bank with bounded scan registers. Map
requests too large for the input port to the reserved width zero.
This retains the probe schedule even on oversized requests. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth before before_spec)
open Arena (Word narrow narrow_ok)
open Slab (Bank)
variable {A k m c : ℕ} {a : Pool m c} {b : Bank}

def testWord (A k m c : ℕ) (b : Bank) (w : Word (cursorWidth c)) : (Bool × ℕ) × ℕ :=
  let j := absFind A m c b (m+1) (narrow A k) (narrow (cursorWidth m) 0)
  let z := absWalk A k c b m
  let nz := before (narrow _ 0) w
  let free := before j.1 (narrow _ m)
  let ok := within (narrow _ c) z.1.2 w
  ((nz.1 && (free.1 && ok.1),j.2.1+z.2.1),j.2.2+z.2.2+nz.2+free.2+ok.2)

def testColumns (A m c i : ℕ) :=
  let d := cursorWidth c
  vacancyFee A m i (min (i+1) m*d)+m*(A+d)+d+cursorWidth m+(d+(d+1))

theorem Image.testWord_eq (h : Image k a b) (hs : stop k m c < 2^A)
    (w : Word (cursorWidth c)) :
    testWord A k m c b w = (a.gate w.val,testColumns A m c a.gap) := by
  have hi := (gap_spec a).1.trans_lt (Packed.vertex_fit m)
  have hu := h.fits.bound.trans_lt (Packed.vertex_fit c)
  have hz := narrow_ok (cursorWidth c) 0 (by positivity)
  simp only [testWord,h.first_eq hs,h.absWalk_eq hs le_rfl,before_spec,within_eq,hz,
    narrow_ok _ _ hi,narrow_ok _ _ hu,narrow_ok _ _ (Packed.vertex_fit m),
    narrow_ok _ _ (Packed.vertex_fit c),Compaction.gate_eq,Pool.Room,Pool.scanCost,testColumns]
  refine Prod.ext (Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl) rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq]

def checkedGate (A k m c : ℕ) (b : Bank) (w : ℕ) :=
  testWord A k m c b ((addr (cursorWidth c) w).getD (narrow _ 0))

theorem Image.checkedGate_eq (h : Image k a b) (hs : stop k m c < 2^A) (w : ℕ) :
    checkedGate A k m c b w = (gate k m c b w,testColumns A m c a.gap) := by
  rw [checkedGate,h.testWord_eq hs,h.gate_eq,addr]
  by_cases hw : w < 2^cursorWidth c
  · simp only [ite_eq_left hw,Option.getD_some,narrow_ok _ _ hw]
  · rw [ite_eq_right hw,oversize a (le_of_not_gt hw)]
    have hz := narrow_ok (cursorWidth c) 0 (by positivity)
    simp [Compaction.gate_eq,Pool.Room,hz]

theorem Image.checkedGate_spec (h : Image k a b) (hs : stop k m c < 2^A) (w : ℕ) :
    checkedGate A k m c b w = ((decide (a.Room w),(min (a.gap+1) m+m)*cursorWidth c),
      testColumns A m c a.gap) := by
  rw [h.checkedGate_eq hs,h.gate_eq,Compaction.gate_eq,Pool.scanCost,Nat.add_mul]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
