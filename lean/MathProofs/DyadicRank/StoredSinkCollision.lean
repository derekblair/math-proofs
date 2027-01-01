import MathProofs.DyadicRank.StoredSinkRoute
import MathProofs.DyadicRank.StoredPadSieve

/-! Each collision branch appends to the current cursor. Protect the
first answer by changing the scratch map of the second summand.
All sign changes use two more gates. -/
noncomputable section
namespace DyadicRank.StoredSink.Driver
open StoredJet (Program Site)
open StoredBuild.Block (shift)
open StoredChain (Inputs)
open Tape (Formula)
open Tape.Formula (slot combine)
variable {n p j : ℕ} {P Q : Program n p}

def empty (n p : ℕ) : Driver (StoredPad.empty n p).code :=
  cons _ _ (nil _)

def plus (v : Driver P.code) (w : Driver Q.code) : Driver (StoredPad.plus P Q).code :=
  let k := P.k+Q.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  ((v.route (shift k 0)).append (w.route (shift k 1))).append
    (cons i (.add i j) (nil _))

def minus (v : Driver P.code) : Driver (StoredPad.minus P).code :=
  let k := P.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  (v.route (shift k 0)).append (cons j (.const (-1)) (cons i (.mul i j) (nil _)))

def acc (F : Fin j → Program n p) (v : ∀ i, Driver (F i).code) (xs : List (Fin j)) :
    Driver (StoredPad.acc F xs).code := by
  induction xs with
  | nil =>
    rw [StoredPad.acc]
    exact empty n p
  | cons i xs ih =>
    rw [StoredPad.acc]
    exact plus ih (v i)

def build (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p)
    (v : ∀ zs, Driver (F zs).code) : Driver (StoredPad.build j w F).code := by
  induction j generalizing F with
  | zero =>
    rw [StoredPad.build]
    exact v []
  | succ j ih =>
    rw [StoredPad.build]
    exact plus (ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun zs => v (w 0 :: zs)))
      (minus (acc (fun i => StoredPad.build j (combine w i) F)
        (fun i => ih (combine w i) F v) (List.finRange j)))

end DyadicRank.StoredSink.Driver
