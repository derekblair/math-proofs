import MathProofs.DyadicRank.MomentWireExchange
import MathProofs.DyadicRank.MomentEmitFeed

/-! The state carried by the mixed-radix loop is now the tape.
The old frame prefix may be arbitrary. The coordinate queries use
the files read back from the tape after the reverse sweep. -/
noncomputable section
namespace DyadicRank.MomentWire
open Batch (bits)
open Cache.Slots (transfer)
open Sieve Sieve.Pinned
open Tape.Ram (scale)
open MomentEmit (footprint sweep)
open MomentSingle (Expr width slots setup coordinateFee)
variable {n p b K L M : ℕ}

def feed (K L b M : ℕ) (f : Expr n p) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) Cells :=
  fun q s =>
    let m := openBank n K L p b s
    let a := width n K p
    let z := convertWeight b q.val M w
    let y := sweep L q.val f (fun j => (z j).1) m.1
    let e := exchange L y.1 s
    let point := fun j =>
      let r := scale q.val e.1 j
      (r.1,(z j).2+r.2+2*transfer a b)
    ⟨point,(2*slots n K p*transfer a b+y.2)+(m.2+e.2.2),e.2.1⟩

set_option maxHeartbeats 1200000 in
theorem feed_good {N : Route.Input n} {f : Expr n p} (ha : MomentSingle.Agrees f N)
    (hf : Tape.Ram.SimpleFormula f) (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun s : Cells => footprint n K L p b ≤ s.length) (feed K L b M f w)
      (fun j => entry N w j.1 j.2) (setup n L p b (width n L p) (bits (L+1)) + moves n K L p b)
      (coordinateFee b (width n L p) (bits M)) q := by
  intro s hs
  obtain ⟨hm,ht⟩ := openBank_eq hs
  obtain ⟨_,hc,hv⟩ := MomentEmit.feed_good ha hf hp hk hl w hw q hq
    (openBank n K L p b s).1 hm
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hy,_⟩ := MomentEmit.sweep_spec hq ha hf hp hl x
    (m := (openBank n K L p b s).1) hm
  obtain ⟨he,hsz,_,hmv⟩ := exchange_eq hy hs
  simp only [feed,hx,he,hsz,ht,hmv]
  simp only [MomentEmit.feed,hx] at hc hv
  exact ⟨hs,Nat.add_le_add_right hc (moves n K L p b),hv⟩

end DyadicRank.MomentWire
