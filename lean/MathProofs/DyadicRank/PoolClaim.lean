import MathProofs.DyadicRank.ReservationCount
import MathProofs.DyadicRank.StackChecks

/-! A pair of bump pointers for the packed destination. The two
adders keep their carries until both new ends have been checked.
The incoming tops are the release mark. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (before before_spec cursorWidth)
open Packed (Table headWidth dataWidth)
open Reservation (Lengths)
variable {n D : ℕ}

def bump (i k cap : Word D) :=
  let s := Bits.adc D i.val k.val 0
  let z := narrow D s.1
  let t := before cap z
  (decide (s.1 < 2^D) && !t.1, z, s.2+t.2+1)

theorem bump_spec (i k cap : Word D) :
    let r := bump i k cap
    (r.1 = true ↔ i.val+k.val ≤ cap.val) ∧
      (i.val+k.val ≤ cap.val → r.2.1.val = i.val+k.val) ∧ r.2.2 = D+D+1 := by
  simp only [bump,Bits.adc_spec D _ _ 0 i.isLt k.isLt (by decide),Nat.add_zero,before_spec]
  refine ⟨?_,fun h => narrow_ok _ _ (h.trans_lt cap.isLt),True.intro⟩
  by_cases h : i.val+k.val < 2^D
  · simp [h,narrow_ok D _ h]
  · have ht := cap.isLt
    simp [h,show ¬ i.val+k.val ≤ cap.val by omega]

/-- Section 76 dispatches one stack instruction and pays for
the capacity test itself. Here the caller already pays for the
two capacity tests and the two ports have no separate dispatch. -/
theorem bump_reserve (i k cap : Word D) :
    let r := bump i k cap
    BufferStack.reserve D cap.val i.val k.val =
      if r.1 then some (r.2.1.val,r.2.2+2) else none := by
  obtain ⟨ht,hv,hc⟩ := bump_spec i k cap
  dsimp only
  rw [BufferStack.reserve_spec cap.isLt i.isLt k.isLt]
  by_cases h : i.val+k.val ≤ cap.val
  · rw [ite_eq_left h,ite_eq_left (ht.mpr h),hv h,hc,two_mul]
  · rw [ite_eq_right h,ite_eq_right (mt ht.mp h)]

structure Store (n : ℕ) where
  mem : Table n
  top : Lengths n

structure Valid (a : Store n) : Prop where
  heads : a.mem.headers.size < 2^headWidth n
  data : a.mem.images.size < 2^dataWidth n
  left : a.top.heads.val ≤ a.mem.headers.size
  right : a.top.data.val ≤ a.mem.images.size

def Room (a : Store n) (k : Lengths n) : Prop :=
  a.top.heads.val+k.heads.val ≤ a.mem.headers.size ∧
  a.top.data.val+k.data.val ≤ a.mem.images.size

def claim (a : Store n) (k : Lengths n) :=
  let h := bump a.top.heads k.heads (narrow _ a.mem.headers.size)
  let d := bump a.top.data k.data (narrow _ a.mem.images.size)
  (h.1 && d.1, (⟨h.2.1,d.2.1⟩ : Lengths n), h.2.2+d.2.2)

variable {a : Store n} {k : Lengths n}

theorem claim_iff (ha : Valid a) (k : Lengths n) :
    (claim a k).1 = true ↔ Room a k := by
  have hh := (bump_spec a.top.heads k.heads (narrow _ a.mem.headers.size)).1
  have hd := (bump_spec a.top.data k.data (narrow _ a.mem.images.size)).1
  simp only [claim,Bool.and_eq_true,hh,hd,narrow_ok _ _ ha.heads,narrow_ok _ _ ha.data,Room]

theorem claim_ends (ha : Valid a) (h : Room a k) :
    let z := (claim a k).2.1
    z.heads.val = a.top.heads.val+k.heads.val ∧ z.data.val = a.top.data.val+k.data.val := by
  exact ⟨(bump_spec a.top.heads k.heads (narrow _ a.mem.headers.size)).2.1
    (by rw [narrow_ok _ _ ha.heads]; exact h.1),
    (bump_spec a.top.data k.data (narrow _ a.mem.images.size)).2.1
    (by rw [narrow_ok _ _ ha.data]; exact h.2)⟩

theorem claim_fee (a : Store n) (k : Lengths n) :
    (claim a k).2.2 = 10*cursorWidth n+2 := by
  have hh := (bump_spec a.top.heads k.heads (narrow _ a.mem.headers.size)).2.2
  have hd := (bump_spec a.top.data k.data (narrow _ a.mem.images.size)).2.2
  simp only [claim,hh,hd]
  unfold headWidth dataWidth
  ring

end DyadicRank.Sieve.Pinned.Discovery.Pool
