import MathProofs.DyadicRank.MomentWidthLive

/-! A price for one prime in terms of the supplied address policy
and a bound on the rank-one field coefficient. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct Cache.Slots
open Arena (word)
open Route (height)

def openPrice (h b W a : ℕ) :=
  let B := grid h b
  fixedPrice h B W a + linear h B W a + 4*multiply h B a

theorem opening_bound (n : ℕ) {b B w W a A : ℕ} (hb : b ≤ B) (hw : w ≤ W) (ha : a ≤ A) :
    openingRow n b w a ≤ openPrice (bits n) B W A := by
  have hg := grid_digits (side_digits n) hb
  exact Nat.add_le_add (Nat.add_le_add (fixed_bound n hg hw ha) (linear_bound n hg hw ha))
    (Nat.mul_le_mul_left 4 (multiply_bound n hg ha))

def inputPrice (b a u m : ℕ) := (2+m)*1*(transfer a (u+1)+transfer a b)

theorem inputs_bound (M m : ℕ) {b B a A : ℕ} (hb : b ≤ B) (ha : a ≤ A) :
    inputTraffic 1 b M m a ≤ inputPrice B A (bits M) m := by
  unfold inputTraffic inputPrice Batch.bits transfer
  gcongr

def prime (h e u j m α q : ℕ) :=
  let b := residue h u j
  let a := address h α
  openPrice h b (wordCap h e) a + inputPrice b a u m + q

theorem prime_bound (n e M m α : ℕ) {q Q : ℕ} (hq : q ≤ Q) :
    primeRow n (WordSieve.bits n M m) (word n e) (ramWidth n (height n) α) M m q ≤
      prime (bits n) (bits e) (bits M) (bits m) m α Q := by
  have hb := residue_digits n M m
  have ha := ram_digits n α
  exact Nat.add_le_add (Nat.add_le_add (opening_bound n hb (arena_digits n e) ha)
    (inputs_bound M m hb ha)) hq

end DyadicRank.MomentWidth
