import MathProofs.DyadicRank.MomentPackedAddrLoop

/-! A single addressed pass at threshold two. Return the switches
from the array that held the names and totals. At order zero there
is no vertex at which to evaluate the threshold. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Batch (bits)
open MomentTrial (Stage Runs Colour base)
open MomentWire (answerBits)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n M p k : ℕ} {G : Input n} {a : Bank}

theorem flags_two (hr : Ready k G a) : flags k n 1 a = MomentDensity.side G 2 := by
  funext i
  have hi : 1 ≤ bits n := positive i le_rfl
  exact congrFun (flags_eq hr hi) i

def once (G : Input n) (p : ℕ) : Stage (Colour n) := fun s =>
  let b := addr (bits n) p
  let t := build b (room n p) G s.toArray
  let f := panel b (room n p) n 1 t.1
  let z := MomentPeel.switches f.1 t.1.toList
  (z.1,z.2.1,(t.2.1+f.2.1)*(b+2)+(adders G+n*MomentDensity.columns (bits n))+
    z.2.2+(t.2.2+f.2.2))

set_option maxHeartbeats 1000000 in
theorem once_spec (G : Input n) (hm : 1 ≤ M) (hp : 3 ≤ p) :
    Runs (answerBits n M p) (once G p) (MomentDensity.side G 2)
      (fee G p+6*n+base G*surcharge (bits n) p) := by
  intro s hs
  have ht := fits n hm hp
  have ha : limit (room n p) n ≤ s.toArray.size := by simpa using ht.trans hs
  let t := build (addr (bits n) p) (room n p) G s.toArray
  obtain ⟨e,r,c,d⟩ := ready p G s.toArray ha
  have he := outside e
  obtain ⟨hf,hc,hd⟩ := panel_bill (address_lt n p _ le_rfl) 1 t.1
  have hflag := hf.trans (flags_two r)
  have hn := (MomentPeel.flags_fit n).trans (MomentPeel.overlay n p hm)
  obtain ⟨hz,hk,hsw⟩ := MomentTrial.switches (MomentDensity.side G 2) hn _
    (hs.trans_eq he.size.symm)
  have h (v : ℕ) : n*v ≤ n*((bits n+1)*v) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hu : probesTotal G+n*(6*bits n+2) ≤ probesAll G := Nat.add_le_add_left (h _) _
  simp only [once,t] at hflag hc hd ⊢
  rw [hflag,c,hc]
  refine ⟨hz,⟨hk.size.trans he.size,fun j hj =>
    (hk.tail j hj).trans (he.tail j (ht.trans hj))⟩,
    Nat.add_le_add (Nat.add_le_add ?_ hsw) ?_⟩
  · unfold fee columnsAll
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.add_le_add_left (h _) _)
  · rw [surcharge,← Nat.mul_assoc]
    refine (Nat.add_le_add d hd).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (hu.trans (probes_le G))

end DyadicRank.MomentPacked.Cursor
