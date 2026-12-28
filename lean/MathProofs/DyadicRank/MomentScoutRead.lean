import MathProofs.DyadicRank.MomentScoutScore
import MathProofs.DyadicRank.MomentFiveRun
import MathProofs.DyadicRank.MomentPeelPanel

/-! An outer probe of the answer covers each repetition. Charge
the logical setup and the actual postorder traffic, regardless
of which of the five counts wins or how large that count is. -/
noncomputable section
namespace DyadicRank.MomentScout
open Batch (bits)
open MomentLocal (reduced)
open MomentRediscover (extra_bound)
open MomentResident (scan scan_spec overlay traffic)
open MomentReuse (Keeps)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def read (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    MomentPeel.Pass ℕ :=
  let G := (MomentPrune.build N M w).1
  let a := scan o G p s
  (minimum N G a.score,a.tape,MomentFive.front N G + a.moves + MomentFusion.fee o N M w)

def rate (h u p : ℕ) :=
  MomentFive.frontRate h + MomentResident.rate h p + MomentFusion.setup h u p

theorem front_le (N : Input n) (M : ℕ) (w : Rows n p) :
    MomentFive.front N (reduced N M w) ≤ (n+1+Arena.entries N)*MomentFive.frontRate (bits n) := by
  have hn : n+1 ≤ n+1+Arena.entries N := Nat.le_add_right _ _
  have he : Arena.entries N ≤ n+1+Arena.entries N := Nat.le_add_left _ _
  have hg : Arena.entries (reduced N M w) ≤ Arena.entries N := MomentPrune.entries_le _ _
  rw [MomentFive.frontRate,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (extra_bound _ hn (hg.trans he)) (extra_bound N hn he)) le_rfl

theorem moves_le (o : Order (Fin n)) (G : Input n) (p z : ℕ) (hz : n+1 ≤ z)
    {s : Cells} (hs : MomentResident.space o G p ≤ s.length) :
    (scan o G p s).moves ≤ z*MomentResident.rate (bits n) p := by
  rw [(scan_spec o G p hs).2.2]
  exact (Nat.le_add_left _ _).trans (traffic o G p z hz)

set_option maxHeartbeats 1200000 in
theorem read_spec (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) {s : Cells}
    (hs : answerBits n M p ≤ s.length) :
    let a := read o N M w s
    a.1 = score o N M w ∧ Keeps (answerBits n M p) s a.2.1 ∧
      a.2.2 ≤ (n+1+Arena.entries N)*rate (bits n) (bits M) p := by
  have hg : (MomentPrune.build N M w).1 = reduced N M w := (MomentPrune.build_spec N hw).1
  have ht := overlay o (reduced N M w) hm hp
  obtain ⟨hv,hk,_⟩ := scan_spec o (reduced N M w) p (ht.trans hs)
  have hn : n+1 ≤ n+1+Arena.entries N := Nat.le_add_right _ _
  have he : Arena.entries N ≤ n+1+Arena.entries N := Nat.le_add_left _ _
  have hmoves := moves_le o (reduced N M w) p _ hn (ht.trans hs)
  have hf := (Nat.le_add_right _ _).trans (MomentFusion.setup_bound o N hw hn he)
  dsimp only [read]
  rw [hg,hv,rate,Nat.mul_add,Nat.mul_add]
  exact ⟨minimum_eq o N M w,⟨hk.size,fun j hj => hk.tail j (ht.trans hj)⟩,
    Nat.add_le_add (Nat.add_le_add (front_le N M w) hmoves) hf⟩

end DyadicRank.MomentScout
