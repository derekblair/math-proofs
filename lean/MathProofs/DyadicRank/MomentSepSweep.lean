import MathProofs.DyadicRank.MomentSepRow

/-! The output list preserves row order. The counters include all
visits, even after finding a second universal row. -/
noncomputable section
namespace DyadicRank.MomentSep.Marks
open Batch (bits)
open MomentDensity (degree)
open Route (Input)
open Sieve.Pinned.Discovery (ids)
variable {n : ℕ} {a : Array Bool}

def sweep (N : Input n) : List (Fin n) → Array Bool → List (Fin n) × ℕ
  | [], _ => ([],0)
  | x :: xs, a =>
    let u := row a (N x)
    let t := sweep N xs u.1
    ((if u.2.1 then x :: t.1 else t.1),u.2.2+t.2)

def hits (N : Input n) (xs : List (Fin n)) := xs.filter fun x => decide (degree N x = n-1)

theorem sweep_eq (N : Input n) (xs : List (Fin n)) (ha : Image ([] : List (Fin n)) a) :
    sweep N xs a = (hits N xs,
      (xs.map fun x => (N x).length).sum*perTarget (bits n)+xs.length*(2*bits n)) := by
  induction xs generalizing a with
  | nil => simp [sweep,hits]
  | cons x xs ih =>
    obtain ⟨hs,hv,hc⟩ := row_eq (N x) ha
    simp only [sweep,ih hs,hv,hc,hits,degree,List.filter_cons,List.map_cons,List.sum_cons,
      List.length_cons]
    exact Prod.ext rfl (by dsimp only; ring)

def collect (N : Input n) :=
  let t := sweep N (List.finRange n) (Array.replicate n false)
  (t.1,n*(bits n+2)+t.2)

def fee (n e : ℕ) := (n+3*e)*(bits n+2)+(e+2*n)*bits n

theorem collect_eq (N : Input n) :
    collect N = (hits N (List.finRange n),fee n (Arena.entries N)) := by
  have h : ((List.finRange n).map fun x => (N x).length).sum = Arena.entries N := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n),ids,Arena.entries]
  simp only [collect,sweep_eq N _ (blank n),h,List.length_finRange,fee,perTarget]
  exact Prod.ext rfl (by dsimp only; ring)

theorem fee_le (N : Input n) : fee n (Arena.entries N) ≤ MomentTrial.base N * perTarget (bits n) := by
  unfold fee MomentTrial.base perTarget
  ring_nf
  omega

end DyadicRank.MomentSep.Marks
