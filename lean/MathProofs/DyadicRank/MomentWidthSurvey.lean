import MathProofs.DyadicRank.MomentWidthPins

/-! Scan and copy prices for the degree-filtered front end.
The key table and output tape share a cursor-width bound. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_mono)
open Cache.Slots.Deferred.Direct Cache.Slots.Deferred
open Cache.Slots (transfer)

def survey (n e h : ℕ) :=
  (n+e)*(3*(h+1)+1) + n*(h+2) + n*(3*transfer h h+h+2) + e*(3*transfer h h+2*h+1)

theorem survey_bound (n e : ℕ) : surveyLimit n e ≤ survey n e (bits n) := by
  have hd : Route.height n ≤ Nat.clog 2 (n+1) := height_digits n
  dsimp only [surveyLimit,survey,Route.step,pinRowFee,pinArcFee,cursorWidth,Batch.bits]
  gcongr

def front (n e α u p h : ℕ) :=
  let probe := (2+p)*n*(transfer α (u+1)+u+1)+1
  let site := n*(2*transfer h h+5*h+4)+h+1+(2+p)*(n*5+1)
  probe+guardFee n p+survey n e h+site

theorem front_bound (n e α M p : ℕ) :
    sparseFront n e α M p ≤ front n e α (bits M) p (bits n) :=
  Nat.add_le_add (Nat.add_le_add le_rfl (survey_bound n e)) le_rfl

def port (h p : ℕ) := bits (2+p)+h

theorem port_bound (n p : ℕ) : cursorWidth ((2+p)*n) ≤ port (bits n) p :=
  Batch.bits_mul _ _

theorem output_bound (n M p : ℕ) :
    outputBits n M p ≤ trials (bits n) (bits M) p := by
  have h : WordSieve.bound n M p ≤ 2*WordSieve.bound n M p := by omega
  exact (bits_mono h).trans ((WordSieve.rounds_le n M p).trans (rounds_bound n M p))

def dense (n p h u : ℕ) :=
  let l := port h p
  (2+p)*n*copyRate l l (trials h u p+1)+(l+1)

theorem dense_bound (n M p : ℕ) :
    sendFee (outputBits n M p+1) ((2+p)*n) ≤ dense n p (bits n) (bits M) := by
  have hl := port_bound n p
  have hk := output_bound n M p
  dsimp only [sendFee,dense,copyRate,transfer]
  gcongr

end DyadicRank.MomentWidth
