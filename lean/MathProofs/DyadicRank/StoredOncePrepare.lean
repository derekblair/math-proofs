import MathProofs.DyadicRank.StoredOncePrice

/-! Save the whole program once. Even at radius zero, where
the sieve requests no primes, the universal program hypothesis
includes three and therefore implies the layout bounds. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Arena (narrow narrow_ok)
open Batch (bits lt_two_pow)
open Tape.Ram (addrBits)
open StoredJet (Program)
open StoredRam (FileOf)
open StoredFast (oddBits)
open StoredSource (capacity width save save_spec Saved)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p L : ℕ} {src : Bank}

theorem three_fits (B : ℕ) : 3 ≤ 2^oddBits 2 B := by
  have h (k : ℕ) : 3 ≤ searchLimit k := by
    exact (show 3 ≤ 8*1*1 by decide).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_pos k))
        (Nat.succ_pos (Nat.clog 2 (k+1))))
  exact (h (Radix.requests B + Nat.clog 2 2)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

def prepare (L : ℕ) (P : Program n p) (src : Bank) :=
  let m := P.code.length+1
  save (bits (capacity n p L)) 0 m P.code (narrow (bits m) 0) src

theorem prepare_spec (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (hd : capacity n p L ≤ src.size) :
    let m := P.code.length+1
    let u := prepare L P src
    Window 0 (0+m*width (addrBits (FileOf P))) src u.1 ∧
      Saved 0 m u.1 0 P.code ∧ u.2 ≤ first n p L := by
  let m := P.code.length+1
  let i := narrow (bits m) 0
  have hz : i.val = 0 := narrow_ok _ _ (by positivity)
  have ha := (StoredSource.fits P hl hk).1
  obtain ⟨hw,_,hs,hc⟩ := save_spec (ha.trans_lt (lt_two_pow _)) (ha.trans hd) P.code i
    (by rw [hz,Nat.zero_add])
  rw [hz] at hs
  exact ⟨hw,hs,hc.trans_le (fits P hl hk).1⟩

end DyadicRank.StoredOnce
