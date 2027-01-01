import MathProofs.DyadicRank.MomentWidthWalk
import MathProofs.DyadicRank.MomentWidthTraffic

/-! Replace the selector width, path price and rank-one leaf charge
by functions of the bit lengths. Retain all arity parameters. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Hier
open MomentGrid (selectWidth selectFee leafRow)

def selector (h R j : ℕ) :=
  let L := h+R*(j+1)
  j*L+j/2*(2*L*L)+L+L

theorem selector_bound (n j : ℕ) {r R : ℕ} (hr : r ≤ R) :
    selectFee n r j ≤ selector (bits n) R j := by
  have hn : n.size ≤ bits n := Nat.size_le.mpr (Batch.lt_two_pow n)
  have hs : r.size ≤ R := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := r))).trans hr
  have hl : selectWidth n r j ≤ bits n+R*(j+1) :=
    Nat.add_le_add hn (Nat.mul_le_mul_right _ hs)
  dsimp only [selectFee,selector]
  gcongr

def leaf (h B α k m j : ℕ) :=
  let R := width h 1 k
  (m*pathRate h 1 R*opColumns B+walk h j R*column B)*bus B α+4*selector h R j

theorem leaf_bound (n α k m j : ℕ) {b B : ℕ} (hb : b ≤ B) :
    leafRow n (Route.height n) b α k m j ≤ leaf (bits n) B α k m j := by
  have hd := height_digits n
  have hu : width (Route.height n) 1 k ≤ width (bits n) 1 k := by
    unfold width
    gcongr
  have hr : 1 ≤ width (Route.height n) 1 k := Nat.le_add_right _ _
  have hp : pathRate (Route.height n) 1 (width (Route.height n) 1 k) ≤
      pathRate (bits n) 1 (width (bits n) 1 k) := by
    unfold pathRate productRate levelRate vectorRate
    gcongr
  have ho : opColumns b ≤ opColumns B := by unfold opColumns; gcongr
  have hw := walk_columns j hd hr hu hb
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul
    (Nat.mul_le_mul_left m hp) ho) hw) (bus_bound hb (le_refl α)))
    (Nat.mul_le_mul_left 4 (selector_bound n j hu))

end DyadicRank.MomentWidth
