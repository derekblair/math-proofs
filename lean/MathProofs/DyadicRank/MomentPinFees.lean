import MathProofs.DyadicRank.MomentFastProfile

/-! Separate the shared CRT transport from the incremental price
of a pin. The bus starts with one consumer and charges each fork. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Radix.Joint

def pinCommon (b k t : ℕ) :=
  t*netFee b k + Radix.PrimeTape.Shift.units b 0 t + k + t*(2*k)

def pinEach (b k t : ℕ) :=
  t*valueFee b k + k + 2*k + t*(2*k) + t*busWidth b k

theorem joint_affine (b k t : ℕ) (hk : 2*b+1 ≤ k) {s : ℕ} (hs : 0 < s) :
    Radix.Joint.limit b k t 0 0 s = pinCommon b k t + s*pinEach b k t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  change Radix.Joint.limit b k t 0 0 (i+1) = pinCommon b k t + (i+1)*pinEach b k t
  unfold Radix.Joint.limit delivery Radix.Joint.transport ports pinCommon pinEach
  rw [(netFee_spec b k hk).1,Nat.add_sub_cancel]
  ring

theorem pinCommon_mono (b k : ℕ) {t u : ℕ} (h : t ≤ u) :
    pinCommon b k t ≤ pinCommon b k u := by
  unfold pinCommon Radix.PrimeTape.Shift.units
  gcongr

theorem pinEach_mono (b k : ℕ) {t u : ℕ} (h : t ≤ u) :
    pinEach b k t ≤ pinEach b k u := by
  unfold pinEach
  gcongr

end DyadicRank.Cache.Slots.Deferred.Direct
