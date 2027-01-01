import MathProofs.DyadicRank.MomentWidthAux
import MathProofs.DyadicRank.MomentWidthBank

/-! Bound the padded inversion and the entire vote coefficient
at the actual doubled dimension. No assumption r ≤ n is needed. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
open Cache.Slots.Deferred.Direct Cache.Slots Sparse

def ballotBits (h s : ℕ) := 4*s+2*h+26

def engine (h s : ℕ) :=
  let b := ballotBits h s
  3*setup (s+2) b+(8*b+148000)*49*SevenWords.price b

def ballot (h s : ℕ) :=
  4*PanelVote.overhead 1 (ballotBits h s) (h+1)+5*(s+2)+engine h s

def vote (h s : ℕ) := (s+2+h+2)*ballot h s+5*(2*(h+1)+2)

theorem double_digits (r : ℕ) : bits (2*r) ≤ bits r+2 :=
  (mul_digits (show bits 2 ≤ 2 from bits_le (by decide)) (le_refl (bits r))).trans (by omega)

theorem ballot_digits (n r : ℕ) :
    Bits.wordWidth (2*r) (limit (Fin n)) ≤ ballotBits (bits n) (bits r) := by
  refine (clog_digits _).trans ((bank_digits (2*r) n).trans ?_)
  unfold ballotBits
  have := double_digits r
  omega

theorem engine_digits (n r : ℕ) :
    PanelVote.engineWidth (2*r) (limit (Fin n)) ≤ ballotBits (bits n) (bits r) := by
  have hs := (side_digits (2*r)).trans (Nat.add_le_add_right (double_digits r) 3)
  refine max_le (ballot_digits n r) ((clog_digits _).trans ((aux_search hs).trans ?_))
  unfold ballotBits
  omega

theorem engine_bound (n r : ℕ) :
    engineRow r (limit (Fin n)) ≤ engine (bits n) (bits r) := by
  have hb := engine_digits n r
  have hs := setup_bound (double_digits r) hb
  dsimp only [engineRow,engine,SevenWords.price,Bits.productCost]
  gcongr

theorem ballot_bound (n r : ℕ) :
    ballotRow r (limit (Fin n)) ≤ ballot (bits n) (bits r) := by
  have hb := ballot_digits n r
  have hk : Nat.clog 2 (limit (Fin n)+1) ≤ bits n+1 := limit_digits n
  have hw : PanelVote.width (2*r) ≤ bits r+2 := double_digits r
  have he := engine_bound n r
  unfold ballotRow ballot PanelVote.overhead
  gcongr

end DyadicRank.MomentWidth
