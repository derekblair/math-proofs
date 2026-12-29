import MathProofs.DyadicRank.StoredNetShiftSum

/-! Two nonzero shifts per pending row cover the collision
accumulator and the final subtraction along any one branch. -/
noncomputable section
namespace DyadicRank.StoredNet.Shift
open StoredChain (Inputs)
open StoredJet (Program Site)
open Tape (Formula)
open Tape.Formula (combine)
variable {n p : ℕ}

def build : (j : ℕ) → Inputs (Fin n) (Site n p) j →
    (List (Fin n → Formula (Site n p)) → Program n p) → Counted n p
  | 0, _, F => (F [],0)
  | j+1, w, F =>
    let top := build j (fun i => w i.succ) (fun zs => F (w 0 :: zs))
    let rest := sum (fun i => build j (combine w i) F) (List.finRange j)
    add top (negate rest)

theorem build_eq (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p) :
    (build j w F).1 = StoredPad.build j w F := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    simp only [build,add_fst,negate,sum_eq,ih,StoredPad.build]

theorem build_bound (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p) :
    Bound (2*j) (build j w F) := by
  induction j generalizing F with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ j ih =>
    have ht := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs))
    have hr := sum_bound (fun i => build j (combine w i) F)
      (fun i => ih (combine w i) F) (List.finRange j)
    rw [Nat.mul_succ]
    exact ht.more.more.add hr.negate

end DyadicRank.StoredNet.Shift
