import MathProofs.DyadicRank.StoredNumberSource

/-! A single source preparation from symbolic registers before all
prime rounds. Numbering is charged only for the actual gates. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Arena (narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredJet (Program)
open StoredSource (capacity Saved)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p L : ℕ} {src : Bank}

def translated (P : Program n p) : Program n p :=
  ⟨P.k,code (perm n p P.k) P.code⟩

def prepare (L : ℕ) (P : Program n p) (src : Bank) :=
  let m := P.code.length+1
  save (bits (capacity n p L)) 0 m P.code (narrow (bits m) 0) src

theorem prepare_spec (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (hd : capacity n p L ≤ src.size) :
    let m := P.code.length+1
    let u := prepare L P src
    Window 0 (0+m*StoredSource.width (width n p P.k)) src u.1 ∧
      Saved 0 m u.1 0 (translated P).code ∧
      u.2 ≤ StoredOnce.first n p L + P.code.length*(3*labelFee n p P.k) := by
  let m := P.code.length+1
  let i := narrow (bits m) 0
  let D := bits (capacity n p L)
  have hz : i.val = 0 := narrow_ok _ _ (by positivity)
  have len : (translated P).code.length = P.code.length := length _ _
  have ha := (StoredSource.fits P hl hk).1
  obtain ⟨hw,_,hs,hc⟩ := StoredSource.save_spec (ha.trans_lt (lt_two_pow _)) (ha.trans hd)
    (translated P).code i (by erw [hz,len,Nat.zero_add])
  obtain ⟨he,ht⟩ := save_eq D 0 m P.code i src
  rw [hz] at hs
  erw [len] at hc
  dsimp only [prepare]
  rw [he]
  exact ⟨hw,hs,ht.trans_le (Nat.add_le_add_right (hc.trans_le (StoredOnce.fits P hl hk).1) _)⟩

end DyadicRank.StoredNumber
