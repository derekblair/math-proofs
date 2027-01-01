import MathProofs.DyadicRank.StoredSinkPrice

/-! Start at zero in a dirty bank. The exclusive cursor passed to
playback is the result of the final increment. The unchanged outer
region starts at the actual stop's end, even if capacity is larger. -/
noncomputable section
namespace DyadicRank.StoredSink
open Arena (narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredJet (Program)
open StoredNumber (width translated)
open StoredSource (capacity Saved)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p L : ℕ} {d : Bank}

def prepare (L : ℕ) (P : Program n p) (d : Bank) : State (L+1) :=
  emit (bits (capacity n p L)) P.code ⟨d,narrow (bits (L+1)) 0,0⟩

theorem prepare_eq (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (d : Bank) :
    let u := prepare L P d
    u.bank = (StoredNumber.prepare L P d).1 ∧
    u.pos.val = P.code.length+1 ∧ u.cost = fee L P := by
  let m := P.code.length+1
  let i := narrow (bits m) 0
  let s : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  have hs : s.pos.val = 0 := narrow_ok _ _ (by positivity)
  have hi : i.val = 0 := narrow_ok _ _ (by positivity)
  obtain ⟨hb,hp,hc⟩ := emit_spec ((fits n p hk).trans_lt (lt_two_pow _))
    (Nat.succ_le_succ hl) P.code s i (hs.trans hi.symm) (by rw [hs,Nat.zero_add])
  refine ⟨hb,hp,hc.trans ?_⟩
  simp only [s,Nat.zero_add,fee]

theorem prepare_spec (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (hd : capacity n p L ≤ d.size) :
    let u := prepare L P d
    let m := P.code.length+1
    Window 0 (0+m*StoredSource.width (width n p P.k)) d u.bank ∧
    Saved 0 m u.bank 0 (translated P).code ∧ u.pos.val = m ∧ u.cost ≤ price n p L := by
  obtain ⟨hb,hp,hc⟩ := prepare_eq P hl hk d
  obtain ⟨hw,hs,_⟩ := StoredNumber.prepare_spec P hl hk hd
  dsimp only
  rw [hb]
  exact ⟨hw,hs,hp,hc.trans_le (fee_le P hl hk)⟩

end DyadicRank.StoredSink
