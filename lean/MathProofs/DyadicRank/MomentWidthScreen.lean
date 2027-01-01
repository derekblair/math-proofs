import MathProofs.DyadicRank.MomentWidthMass

/-! A polynomial in order and weight lengths for a fixed pattern.
The divisor product no longer occurs in the screening coefficient. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
open Cache.Slots.Deferred.Direct
open Arena Route

def division (h w j m : ℕ) :=
  let x := mass h w j m
  187200*x*((4*h+12+2*residue h w j)+2)^2+3044*x

def screening (h w j m : ℕ) :=
  let b := residue h w j
  2*(b+3)*((b+2)*table h w j m)+(8*b+43)*division h w j m

theorem division_bound (n M m : ℕ) :
    dividerRow n (loss n) (WordSieve.rounds n M m) ≤
      division (bits n) (bits M) (bits m) m := by
  let x := massRow n (loss n) (WordSieve.rounds n M m)
  have hw := mul_digits (show bits 36 ≤ 6 from bits_le (by decide))
    (mul_digits (succ_digits n) (mass_digits n M m))
  have hb : Nat.clog 2 (36*((n+1)*x)) ≤ 4*bits n+12+2*residue (bits n) (bits M) (bits m) :=
    (clog_digits _).trans (hw.trans (by omega))
  have hx := mass_bound n M m
  dsimp only [dividerRow,division]
  gcongr

theorem screen_bound (n M m : ℕ) :
    screenRow n (loss n) (WordSieve.rounds n M m) ≤
      screening (bits n) (bits M) (bits m) m := by
  have hb := table_digits n M m
  have hw := (mark_digits _).trans (Nat.add_le_add_right hb 3)
  have ht := table_bound n M m
  have hc := residue_digits n M m
  have hd := division_bound n M m
  dsimp only [screenRow,screening]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw)
    (Nat.mul_le_mul (Nat.add_le_add_right hc 2) ht))
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hb) 43) hd)

theorem boards_screen_bound {n : ℕ} (o : Order (Fin n)) (N : Input n) (M m : ℕ) :
    let D := Cache.Slots.divisors (depth o) o.vertices
      (Cache.Slots.boards 0 o (restore n (Arena.compile o N)))
    (PrimeTable.framedTree.run D (Radix.requests (WordSieve.bound n M m))).2 ≤
      (n+1)*screening (bits n) (bits M) (bits m) m :=
  (boards_screen_rows o N M m).trans (Nat.mul_le_mul_left _ (screen_bound n M m))

end DyadicRank.MomentWidth
