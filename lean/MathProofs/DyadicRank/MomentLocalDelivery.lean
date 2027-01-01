import MathProofs.DyadicRank.MomentLocalFilter

/-! The stored answer refers to the original signed job. The
admission sizes use the formula generated on the surviving lists. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open Cache (readInts)
open MomentWire (Cells need port word dump answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r : ℕ}

def Delivered (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s t : Cells) (r : ℕ) : Prop :=
  let y := filtered o N M w s t
  (∃ z, y.1 = some z ∧ readInts (Role p) (Fin n) z.data = Matrix.of (Pinned.entry N w) ∧
    z.data.size = (2+p)*n ∧ z.tape = dump (word _) z.data ++ t.drop (answerBits n M p) ∧
    z.tape.length = t.length) ∧ y.2 ≤ filteredPrice n (Arena.entries N) r p M

set_option maxHeartbeats 1200000 in
theorem filtered_fast (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : root o (reduced N M w) p ≤ 2^depth o + quota n (Arena.entries N) r p) {s t : Cells}
    (hs : need o (reduced N M w) M p ≤ s.length) (ht : port n M p ≤ t.length) :
    Delivered o N M w s t r := by
  let G := reduced N M w
  have hg : ∀ x, x ∉ G x := MomentPrune.loopless _ hn
  have he : Arena.entries G ≤ Arena.entries N := MomentPrune.entries_le _ _
  have hv : Pinned.entry G w = Pinned.entry N w := MomentPrune.entry_eq N hw
  obtain ⟨ha,hc⟩ := MomentWire.run_spec o G hg M w hm hw (size_for o G h) hs ht
  rw [hv] at ha
  rw [Delivered,filtered_eq o N M w hw s t]
  exact ⟨ha,Nat.add_le_add (MomentPrune.build_spec N hw).2
    (hc.trans ((price_mono he _ _ _ _ _).trans (rank_price _ _ _ hr hp)))⟩

end DyadicRank.MomentLocal
