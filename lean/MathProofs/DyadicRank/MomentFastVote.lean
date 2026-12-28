import MathProofs.DyadicRank.MomentFastPanel

/-! Include candidate reduction, index checks, key comparison and all
modular ballots, then the signed determinant on the winning rows. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale)
variable {r p : ℕ}

def ballotRow (r W : ℕ) :=
  4*PanelVote.overhead 1 (Bits.wordWidth (2*r) W) (Nat.clog 2 (W+1)) +
    5*PanelVote.width (2*r) + engineRow r W

theorem ballot_scale (W : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    PanelVote.voteFee (2*r) W ≤ rankScale r p * ballotRow r W := by
  let b := Bits.wordWidth (2*r) W
  let k := Nat.clog 2 (W+1)
  have hh : PanelVote.overhead (2*r) b k ≤
      rankScale r p * (4*PanelVote.overhead 1 b k) := by
    have h := Nat.mul_le_mul_right (4*PanelVote.overhead 1 b k) (MomentGrid.square_le_scale hr hp)
    refine le_trans (le_of_eq ?_) h
    unfold PanelVote.overhead
    ring
  have hw : 2*(2*r)+1 ≤ 5*rankScale r p := by have := rank_le_scale hr hp; omega
  refine (Nat.add_le_add (Nat.add_le_add hh (Nat.mul_le_mul_right
    (PanelVote.width (2*r)) hw)) (engine_scale W hr hp)).trans_eq ?_
  dsimp only [ballotRow,b,k]
  ring

def voteRow (n r : ℕ) :=
  logs (2*r) (limit (Fin n)) * ballotRow r (limit (Fin n)) + 5*keyFee n

theorem vote_scale (n : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    voteRate n r ≤ rankScale r p * voteRow n r := by
  have hk : 1+4*r ≤ 5*rankScale r p := by have := rank_le_scale hr hp; omega
  have hb := Nat.mul_le_mul_left (logs (2*r) (limit (Fin n))) (ballot_scale (limit (Fin n)) hr hp)
  refine (Nat.add_le_add hb (Nat.mul_le_mul_right (keyFee n) hk)).trans_eq ?_
  unfold voteRow
  ring

def divisorRow (n r : ℕ) :=
  (Nat.clog 2 (limit (Fin n))+4)*Bits.boardRate (Fin n) r*7

theorem divisor_scale (n : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    Bits.divisorRate (Fin n) r ≤ rankScale r p * divisorRow n r := by
  unfold Bits.divisorRate divisorRow
  exact (Nat.mul_le_mul_left _ (panels_scale hr hp).1).trans_eq (by ring)

end DyadicRank.Cache.Slots.Deferred.Direct
