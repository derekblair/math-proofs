import MathProofs.DyadicRank.StoredCutVolume
import MathProofs.DyadicRank.TileController
import MathProofs.DyadicRank.RemainderTree

/-! A uniform working width from the host order, path envelope
and arity. The selector does not first compute the power in order
to determine its width. -/
namespace DyadicRank.StoredHead
open Batch (bits lt_two_pow)
open StoredCut (span)
open TileController (power below)
variable {n p D k i m t : ℕ}

def precision (n p D : ℕ) := bits (n+n+D)*(p/2+1)+1

theorem precision_fit (n p D : ℕ) : n+n+D < 2^precision n p D := by
  refine (lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  rw [precision,Nat.mul_succ]
  omega

theorem power_fit {R : ℕ} (h : R ≤ D) : R^(p/2) < 2^precision n p D := by
  let a := bits (n+n+D)
  have hr : R ≤ 2^a := (h.trans (Nat.le_add_left _ (n+n))).trans (lt_two_pow _).le
  have he := Nat.pow_le_pow_left hr (p/2)
  rw [← pow_mul] at he
  refine he.trans_lt (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide)
    (show a*(p/2)+1 ≤ precision n p D by
      change a*(p/2)+1 ≤ a*(p/2+1)+1
      rw [Nat.mul_succ]
      omega)))
  rw [pow_succ]
  have hp : 0 < 2^(a*(p/2)) := by positivity
  omega

def decideBody (w p m t k i : ℕ) :=
  let a := Bits.adc w k i 0
  let r := Bits.adc w a.1 i 1
  let s := Bits.adc w m t 0
  let z := power w r.1 (p/2)
  let c := below w s.1 z.1
  (a.1,c.1,a.2+r.2+s.2+z.2+c.2)

def decisionFee (w p : ℕ) := w+w+w+(p/2)*(2*w*w)+w

theorem decideBody_eq (p : ℕ) (hm : m ≤ n) (ht : t ≤ n) (hi : span k i ≤ D) :
    let w := precision n p D
    decideBody w p m t k i =
      (k+i,decide (m+t < (span k i)^(p/2)),decisionFee w p) := by
  let w := precision n p D
  have hb : n+n+D < 2^w := precision_fit _ _ _
  have hs : k+i+i+1 ≤ D := hi
  have hp : (span k i)^(p/2) < 2^w := power_fit hi
  have hr := TileController.power_spec w (span k i) (p/2) (Nat.succ_pos _) hp
  dsimp only [span] at hr hp ⊢
  simp only [decideBody,Bits.adc_spec w k i 0 (by omega) (by omega) (by decide),
    Nat.add_zero,Bits.adc_spec w (k+i) i 1 (by omega) (by omega) (by decide),
    Bits.adc_spec w m t 0 (by omega) (by omega) (by decide),
    hr,TileController.below_spec w (m+t) _ (by omega) hp,decisionFee]

end DyadicRank.StoredHead
