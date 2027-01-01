import MathProofs.DyadicRank.MomentChoiceFront

/-! A complete logical charge in terms of the smaller count, with
the two possible tape boundaries and the original signed targets. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentLocal (reduced)
open MomentWire (Cells)
open MomentReuse (Answer)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  n+1+Arena.entries N + jobs o (reduced N M w) p

def totalRate (h u p : ℕ) := frontRate h u p + solver h u p

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Reply n M p :=
  let a := MomentPrune.build N M w
  let t := survey o a.1 p
  let y := if t.1 then walk a.1 M w s else MomentReuse.run o a.1 M w s
  (y.1,a.2+t.2+y.2)

theorem run_eq (o : Order (Fin n)) (N : Input n) (w : Rows n p) (hw : ∀ j, small M (w j))
    (s : Cells) :
    let G := reduced N M w
    let y := branch o G M w s
    run o N M w s = (y.1,(MomentPrune.build N M w).2 + (survey o G p).2 + y.2) := by
  simp only [run,(MomentPrune.build_spec N hw).1,reduced,branch]
  rfl

theorem run_iff (o : Order (Fin n)) (N : Input n) (w : Rows n p) (hw : ∀ j, small M (w j))
    (s : Cells) :
    (run o N M w s).1 ≠ none ↔ request o (reduced N M w) M p ≤ s.length := by
  rw [run_eq o N w hw s]
  exact branch_iff _ _ _ _ _

def Correct (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Prop :=
  let G := reduced N M w
  request o G M p ≤ s.length → Answer N M w s (work o G M p) (run o N M w s).1

set_option maxHeartbeats 1200000 in
theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Correct o N M w s ∧ (run o N M w s).2 ≤ units o N M w * totalRate (bits n) (bits M) p := by
  let G := reduced N M w
  let z := units o N M w
  have hnz : n+1 ≤ z := by unfold z units; omega
  have hez : Arena.entries N ≤ z := by unfold z units; omega
  have hj : n+1+jobs o G p ≤ z := by unfold z units G; omega
  have he : Arena.entries G ≤ Arena.entries N := MomentPrune.entries_le _ _
  have hv : Pinned.entry G w = Pinned.entry N w := MomentPrune.entry_eq N hw
  obtain ⟨ha,hc⟩ := branch_spec o G (MomentPrune.loopless _ hn) M w hm hw hp s (he.trans hez) hj
  unfold Answer at ha
  rw [hv] at ha
  unfold Correct
  rw [run_eq o N w hw s,totalRate,Nat.mul_add]
  exact ⟨ha,Nat.add_le_add (front_bound N o hw hnz hez) hc⟩

end DyadicRank.MomentChoice
