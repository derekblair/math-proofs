import MathProofs.DyadicRank.MomentSepLedger

/-! Poll every leaf on the tape returned by its predecessor.
The counter additions are paid separately at the comparison width. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentTrial (Runs survey base sends)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p : ℕ} {N G : Input n} {w : Rows n p}

def Polled (N : Input n) (z : Writer n M p) :=
  Runs (answerBits n M p) z.poll z.units ((z.joins+1)*survey N M p)

theorem poll_call (o : Order (Fin n)) (he : Arena.entries G ≤ Arena.entries N)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Polled N (call o G M w) := by
  refine Runs.raise (c := survey G M p+0) ?_ ?_
  · dsimp only [call]
    apply Runs.next (MomentTrial.read o G w hm hw hp)
    exact sends _ _ _
  · simp only [call,Nat.zero_add,Nat.one_mul,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left he _)

theorem poll_join {l r : Writer n M p} (hl : Polled N l) (hr : Polled N r) :
    Polled N (join l r) := by
  have he : ((join l r).joins+1)*survey N M p =
      (l.joins+1)*survey N M p + ((r.joins+1)*survey N M p+0) := by
    dsimp only [join]
    ring
  unfold Polled at hl hr ⊢
  rw [he]
  dsimp only [join]
  apply Runs.next hl
  apply Runs.next hr
  exact sends _ _ _

theorem poll_seven (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Polled N (seven o N S f M w) := by
  have ha (a c : Flag n) := poll_call o (star_le N S) hm (small_box hw a c) hp
  have hs (b : Bool) (a c : Flag n) := poll_call o (side_le N S f b) hm (small_box hw a c) hp
  have ht (b : Bool) : Polled N (lateral o N S f M w b) :=
    poll_join (hs b (outer S f b) (inner S f b)) (ha (outer S f b) (outer S f (!b)))
  exact poll_join
    (poll_join (ha (hub S) (hub S))
      (poll_join (hs false (hub S) (outer S f false)) (hs true (hub S) (outer S f true))))
    (poll_join (ht false) (ht true))

end DyadicRank.MomentSep
