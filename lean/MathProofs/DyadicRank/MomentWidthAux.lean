import MathProofs.DyadicRank.MomentWidthArena

/-! Cover padded and unpadded auxiliary searches with one price. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le bits_mono)
open Cache.Slots.Deferred.Direct
variable {x h b B : ℕ}

def grid (h b : ℕ) := max b (2*h+22)

def setup (h B : ℕ) :=
  let a := 2*h+22
  168*(h+8+1)*(2*(a+3)*(a+2)+(B+1))+(B+1)+Rank48.setupCost B

theorem side_digits (n : ℕ) : bits (side n) ≤ bits n+3 :=
  ((bits_mono (side_bound n)).trans (mul_digits (show bits 2 ≤ 2 from bits_le (by decide))
    (succ_digits n))).trans (by omega)

theorem aux_digits (hx : bits x ≤ h+3) : bits (x+18) ≤ h+8 :=
  (sum_digits hx (show bits 18 ≤ 5 from bits_le (by decide))).trans (by omega)

theorem aux_search (hx : bits x ≤ h+3) : bits (searchLimit (x+18)) ≤ 2*h+22 :=
  (search_digits _).trans (by have := aux_digits hx; omega)

theorem grid_digits (hx : bits x ≤ h+3) (hb : b ≤ B) :
    MomentGrid.bits x b ≤ grid h B :=
  max_le_max hb ((clog_digits _).trans (aux_search hx))

theorem setup_bound (hx : bits x ≤ h) (hb : b ≤ B) :
    setupUnit x b ≤ setup h B := by
  have hs := (side_digits x).trans (Nat.add_le_add_right hx 3)
  have hl : Nat.clog 2 (side x+19) ≤ h+8 := aux_digits hs
  have hw := (mark_digits _).trans (Nat.add_le_add_right (aux_search hs) 3)
  have hn := (clog_digits _).trans (aux_search hs)
  dsimp only [setupUnit,setup,Rank48.setupCost,Bits.productCost]
  gcongr

theorem search_bound (hx : bits x ≤ h) (hb : b ≤ B) :
    MomentGrid.searchRow x b ≤ setup h B := by
  have hs : bits x ≤ h+3 := by omega
  have hl : Nat.clog 2 (x+19) ≤ h+8 := aux_digits hs
  have hw := (mark_digits _).trans (Nat.add_le_add_right (aux_search hs) 3)
  have hn := (clog_digits _).trans (aux_search hs)
  have hp : (152 : ℕ) ≤ 168 := by decide
  dsimp only [MomentGrid.searchRow,setup,Rank48.setupCost,Bits.productCost]
  gcongr

end DyadicRank.MomentWidth
