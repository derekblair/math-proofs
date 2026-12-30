import MathProofs.DyadicRank.StoredSinkLinks

/-! A summation can route an old occurrence through every left
operand in the list. Charge those passes, the sign and the parent
addition before descending to one fewer pending row. -/
noncomputable section
namespace DyadicRank.StoredSink.Links
open StoredChain (Inputs)
open StoredJet (Site)
open Tape (Formula)
open Tape.Formula (combine)
variable {n p j d : ℕ}

def acc (f : Fin j → Counted n p) : List (Fin j) → Counted n p
  | [] => (StoredPad.empty n p,0)
  | i::is => plus (acc f is) (f i)

theorem acc_eq (f : Fin j → Counted n p) (is : List (Fin j)) :
    (acc f is).1 = StoredPad.acc (fun i => (f i).1) is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [acc,plus,ih,StoredPad.acc]

theorem acc_bound (f : Fin j → Counted n p) (hf : ∀ i, Bound d (f i)) (is : List (Fin j)) :
    Bound (d+is.length) (acc f is) := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [List.length_cons,acc,← Nat.add_assoc]
    exact ih.plus ((hf i).raise (Nat.le_add_right _ _))

def layers : ℕ → ℕ
  | 0 => 1
  | j+1 => layers j + j + 2

theorem twice (j : ℕ) : 2*layers j = (j+1)*(j+2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layers,Nat.mul_add,Nat.mul_add,ih]
    ring

def build : (j : ℕ) → Inputs (Fin n) (Site n p) j →
    (List (Fin n → Formula (Site n p)) → Counted n p) → Counted n p
  | 0, _, F => F []
  | j+1, w, F =>
    let top := build j (fun i => w i.succ) (fun zs => F (w 0 :: zs))
    let rest := acc (fun i => build j (combine w i) F) (List.finRange j)
    plus top (minus rest)

theorem build_eq (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Counted n p) :
    (build j w F).1 = StoredPad.build j w (fun zs => (F zs).1) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih => simp only [build,plus,minus,acc_eq,ih,StoredPad.build]

theorem build_bound (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Counted n p) (hf : ∀ zs, Bound 1 (F zs)) :
    Bound (layers j) (build j w F) := by
  induction j generalizing F with
  | zero => exact hf []
  | succ j ih =>
    have ht := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun zs => hf _)
    have ha := acc_bound (fun i => build j (combine w i) F)
      (fun i => ih (combine w i) F hf) (List.finRange j)
    rw [List.length_finRange] at ha
    rw [build,layers]
    exact (ht.raise (show layers j ≤ layers j+j+1 by omega)).plus ha.minus

end DyadicRank.StoredSink.Links
