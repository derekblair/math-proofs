import MathProofs.DyadicRank.StoredQuotTerms

/-! A difference of two ordered sums. The outer scan visits
fixed points. A row contributes just the jobs on its touched list. -/
namespace DyadicRank.StoredQuot
open Finset Tape.Formula
open Route (Panel Input)
open MomentTwin (Maps)
open Sieve.Pinned.Discovery (prepare images)
variable {n : ℕ}

def jobs (p : ℕ) (b c : Panel n) (x : Fin n) : List (Expr n p) :=
  let u := bucket b c x
  u.touched.map fun y => piece (.inr (false,x)) (.inr (true,y)) (images u y)

def correction (p : ℕ) (b : Panel n) (x : Fin n) : Expr n p :=
  piece (.inl (.inl false,x)) (.inl (.inl true,x)) (back b x)

def main (N : Input n) (C : Maps n) (p : ℕ) : Expr n p :=
  let b := (prepare N).1
  let c := (restrict N C.right).1
  let ts := (reps C.left).flatMap (jobs p b c)
  node false (collect id ts) (node true (collect (correction p b) (List.finRange n)) (.lit (-1)))

def generate (N : Input n) (p : ℕ) : StoredJet.Program n p :=
  let C := labels N
  StoredBind.program (sums C p) (main N C p)

theorem reduce_rows {I A : Type} [AddCommMonoid A] (f : I → A) (g : Fin n → List I)
    (l : List (Fin n)) (hd : l.Nodup) :
    ((l.flatMap g).map f).sum = ∑ x ∈ l.toFinset, ((g x).map f).sum := by
  rw [List.sum_toFinset _ hd]
  clear hd
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

end DyadicRank.StoredQuot
