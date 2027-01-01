import MathProofs.DyadicRank.MomentPackedSurvey
import MathProofs.DyadicRank.MomentPackedFrame

/-! Generate each threshold from the actual array returned by
the preceding surveys. Keep the old bid on equality. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentDensity (slate)
open MomentTrial (Stage Runs Bid bind checkBid best bill choose compete one)
open MomentWire (Cells)
open MomentReuse (Keeps)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def duel (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (a : Bid n) (f : MomentTrial.Colour n) : Stage (Bid n) :=
  bind (checkBid o N M w f) (compete a)

theorem duel_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (j : ℕ) :
    let a := best (MomentTrial.charge o N M w) (slate N) j
    let f := slate N j
    Runs (room n p) (duel o N M w a f) (choose a (f,MomentTrial.charge o N M w f)) (one N M p) := by
  dsimp only [duel,one]
  apply Runs.next (check_room o N hn w hw (slate N j))
  apply MomentTrial.compete_spec
  · rw [MomentTrial.actual]
    exact MomentTrial.charge_lt _ _ _ _ _
  · exact MomentTrial.charge_lt o N M w (slate N j)

def loop (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) : ℕ → Stage (Bid n)
  | 0 => bind (MomentScout.read o N M w) fun v => MomentTrial.send ((fun _ => false),v) 0
  | j+1 => bind (loop o N M w j) fun a s =>
      duel o N M w a (flags (room n p) n j s.toArray) s

set_option maxHeartbeats 1200000 in
theorem loop_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (s : Cells)
    (hr : Ready (room n p) N s.toArray) (hs : room n p ≤ s.length)
    (j : ℕ) (hj : j ≤ bits n+1) :
    let v := loop o N M w j s
    v.1 = best (MomentTrial.charge o N M w) (slate N) j ∧ Keeps (room n p) s v.2.1 ∧
      v.2.2 ≤ bill N M p j := by
  induction j with
  | zero =>
    have hz : Runs (room n p) (loop o N M w 0)
        (best (MomentTrial.charge o N M w) (slate N) 0) (bill N M p 0) := by
      rw [loop,best,MomentTrial.single,bill,Nat.zero_mul]
      apply Runs.next (read_room o N hn w hw)
      exact MomentTrial.sends _ _ _
    exact hz s hs
  | succ j ih =>
    have hj' : j ≤ bits n := Nat.le_of_succ_le_succ hj
    obtain ⟨he,hk,hc⟩ := ih (Nat.le.step hj')
    have hf := flags_eq (hr.retain hk) hj'
    obtain ⟨hu,hv,hd⟩ := duel_spec o N hn w hw j (loop o N M w j s).2.1 (hs.trans_eq hk.size.symm)
    have hb : bill N M p (j+1) = bill N M p j + one N M p := by
      rw [bill,bill,Nat.succ_mul,Nat.add_assoc]
    rw [loop,best,hb]
    dsimp only [MomentTrial.bind]
    rw [he,hf]
    exact ⟨hu,hk.step hv,Nat.add_le_add hc hd⟩

end DyadicRank.MomentPacked
