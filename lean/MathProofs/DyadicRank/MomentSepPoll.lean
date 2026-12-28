import MathProofs.DyadicRank.MomentSepLedger

/-! Poll every leaf on the tape returned by its predecessor.
The same width works down the tree because all prices are nonnegative. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentTrial (Runs survey base sends)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p : ℕ} {N G : Input n} {w : Rows n p}

def pollFee (N : Input n) (M p B j : ℕ) :=
  (j+1)*(survey N M p+(Arena.entries N+2)*B)+j*B

def Polled (N : Input n) (z : Writer n M p) :=
  ∀ B, z.units < 2^B →
    Runs (answerBits n M p) (z.poll B) z.units (pollFee N M p B z.joins)

theorem poll_call (o : Order (Fin n)) (he : Arena.entries G ≤ Arena.entries N)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Polled N (call o G M w) := by
  intro B h
  have ht : base G + MomentScout.score o G M w < 2^B := h
  refine Runs.raise (c := survey G M p+(Arena.entries G+2)*B) ?_ ?_
  · exact Runs.next (b := quoteLeaf B G) (MomentTrial.read o G w hm hw hp) (quote_leaf G ht)
  · simp only [pollFee,call,Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left he _))
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right he 2))

theorem poll_join {l r : Writer n M p} (hl : Polled N l) (hr : Polled N r) :
    Polled N (join l r) := by
  intro B h
  change l.units+r.units < 2^B at h
  have he : pollFee N M p B (join l r).joins =
      pollFee N M p B l.joins + (pollFee N M p B r.joins+B) := by
    dsimp only [join,pollFee]
    ring
  rw [he]
  dsimp only [join]
  apply Runs.next (hl B (by omega))
  apply Runs.next (hr B (by omega))
  exact combine_eq h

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
