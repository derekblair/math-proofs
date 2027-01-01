import MathProofs.DyadicRank.MomentScoutScore
import MathProofs.DyadicRank.MomentPeelGate

/-! Subtract the common raw input allowance before comparing
candidates. This keeps repeats out of every comparison word. -/
noncomputable section
namespace DyadicRank.MomentTrial
open Batch (bits)
open MomentIsland (part Closed)
open MomentPeel (both splitCost)
open MomentScout (score)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

abbrev Colour (n : ℕ) := Fin n → Bool
abbrev Bid (n : ℕ) := Colour n × ℕ

def base (N : Input n) := n+1+Arena.entries N

def charge (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (f : Colour n) :=
  if both N f then n+1+score o (part N f false) M w+score o (part N f true) M w
  else score o N M w

theorem charge_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (f : Colour n) :
    base N + charge o N M w f =
      if both N f then splitCost o N M w f else MomentFive.units o N M w := by
  have he := MomentIsland.entries N f
  simp only [base,charge,splitCost,MomentScout.units_eq]
  split <;> omega

theorem single (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    charge o N M w (fun _ => false) = score o N M w := by
  have h : ¬ both N (fun _ => false) = true := by
    intro he
    obtain ⟨_,hx,_⟩ := (MomentPeel.live_iff _ _ _).mp ((MomentPeel.both_iff _ _).mp he).2.2
    cases hx
  rw [charge,ite_eq_right h]

theorem charge_le (o : Order (Fin n)) {N : Input n} (M : ℕ) (w : Rows n p)
    {f : Colour n} (hc : Closed N f) :
    base N + charge o N M w f ≤ splitCost o N M w f := by
  rw [charge_eq]
  split
  · exact le_rfl
  next h =>
    unfold splitCost
    rcases MomentPeel.unsplit hc h with e | e
    · rw [e]; exact Nat.le_add_right _ _
    · rw [e]; exact Nat.le_add_left _ _

def width (n : ℕ) := MomentTicket.width (bits n)

theorem score_lt (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    score o N M w < 2^(3*bits n) :=
  (Batch.lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (MomentScout.digits o N M w))

theorem charge_lt (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (f : Colour n) :
    charge o N M w f < 2^width n := by
  have hn : n < 2^(3*bits n) := (Batch.lt_two_pow n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hx := score_lt o N M w
  have hl := score_lt o (part N f false) M w
  have hr := score_lt o (part N f true) M w
  rw [width,MomentTicket.width,pow_add,show (2:ℕ)^2 = 4 by decide,charge]
  split <;> omega

end DyadicRank.MomentTrial
