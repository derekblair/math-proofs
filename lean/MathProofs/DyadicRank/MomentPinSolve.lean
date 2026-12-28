import MathProofs.DyadicRank.MomentPinSurvey

/-! One extra pass over the input and the flags. A rejection skips
the row comparisons, the blocked host and the complete prime stream. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p M : ℕ}

def siteFee (n p : ℕ) :=
  let d := cursorWidth n
  n*(2*transfer d d+5*d+4) + d+1 + (2+p)*(n*5+1)

def sparseFront (n e α M p : ℕ) :=
  probeLimit n p α M + guardFee n p + surveyLimit n e + siteFee n p

def sparseProfile (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (old : BankWord n M p) : (Coordinate n p → ℤ) × ℕ :=
  let d := surveyPins N
  let a := probeBill α M w + (profileGuard M w).2 + d.2 + siteFee n p
  if pinGate d.1 M w then
    let t := runPins PrimeTable.framedTree A α o N hr hr' M w (sparsePins d.1 M w) old
    (restoreSparse d.1 M w t.1,a+testColumns M w+(keyPass M w).2+t.2)
  else (fun _ => 0,a)

def sparseBudget (A α r M : ℕ) (N : Input n) (w : Rows n p) :=
  let d := pinDegrees N
  let e := Arena.entries N
  let a := sparseFront n e α M p
  if pinGate d M w then
    a+testLimit n p M+keyFee n p+pinsFast n A α e r M p (sparsePins d M w).card
  else a

theorem sparseFront_le (α : ℕ) (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    probeBill α M w + (profileGuard M w).2 + (surveyPins N).2 + siteFee n p ≤
      sparseFront n (Arena.entries N) α M p := by
  rw [probeBill_eq α hw,profileGuard_fee]
  exact Nat.add_le_add_right (Nat.add_le_add_left (surveyPins_le N) _) _

end DyadicRank.Cache.Slots.Deferred.Direct
