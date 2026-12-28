import MathProofs.DyadicRank.MomentPruneFilter

/-! The scan tests every raw occurrence, including duplicates. It
emits a vertex word and a continuation bit only on a hit. The
three mask flags per vertex are read through shared tables. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Batch (bits)
open Cache.Slots (transfer)
open Finset Route
variable {n : ℕ}

def testPrice (h : ℕ) := h+4*transfer h 1+5

def scan (s : Masks n) (x : Fin n) : List (Fin n) → List (Fin n) × ℕ
  | [] => ([],1)
  | y::ys =>
    let t := scan s x ys
    let c := t.2 + testPrice (bits n)
    if keep s x y then (y::t.1,c+(bits n+1)) else (t.1,c)

theorem scan_spec (s : Masks n) (x : Fin n) (ys : List (Fin n)) :
    (scan s x ys).1 = ys.filter (keep s x) ∧
    (scan s x ys).2 = 1 + ys.length*testPrice (bits n) +
      (ys.filter (keep s x)).length*(bits n+1) := by
  induction ys with
  | nil => simp [scan]
  | cons y ys ih =>
    by_cases h : keep s x y = true
    · constructor
      · simp only [scan,List.filter_cons,ite_eq_left h,ih.1]
      · simp only [scan,List.filter_cons,ite_eq_left h,List.length_cons,ih.2,Nat.succ_mul]
        omega
    · constructor
      · simp only [scan,List.filter_cons,ite_eq_right h,ih.1]
      · simp only [scan,List.filter_cons,ite_eq_right h,List.length_cons,ih.2,Nat.succ_mul]
        omega

def pass (s : Masks n) (N : Input n) : Input n × ℕ :=
  (fun x => (scan s x (N x)).1,∑ x, (scan s x (N x)).2)

def scanPrice (n e f h : ℕ) := n+e*testPrice h+f*(h+1)

theorem pass_spec (s : Masks n) (N : Input n) :
    (pass s N).1 = prune s N ∧
    (pass s N).2 = scanPrice n (Arena.entries N) (Arena.entries (prune s N)) (bits n) := by
  constructor
  · exact funext fun x => (scan_spec s x (N x)).1
  · simp only [pass,scanPrice,scan_spec,prune,Arena.entries,sum_add_distrib,
      ← Finset.sum_mul,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one]

end DyadicRank.MomentPrune
