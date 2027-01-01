import MathProofs.DyadicRank.MomentSepSweep
import MathProofs.DyadicRank.MomentSepDispatch

/-! Inspect at most the first two constructors for the branch.
The set used by the seven-call writer comes from the marked rows.
Materializing it for repeated membership queries is still logical. -/
noncomputable section
namespace DyadicRank.MomentSep.Marks
open MomentDensity (degree)
open MomentJoint (findHub)
open MomentWire (Cells)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

def many : List (Fin n) → Bool
  | _ :: _ :: _ => true
  | _ => false

theorem many_iff (xs : List (Fin n)) : many xs = true ↔ 1 < xs.length := by
  cases xs with
  | nil => simp [many]
  | cons x xs => cases xs <;> simp [many]

theorem first (N : Input n) (xs : List (Fin n)) :
    (hits N xs).head? = xs.find? (fun x => decide (degree N x = n-1)) := by
  rw [hits,List.head?_filter]

theorem hit_set (N : Input n) : (hits N (List.finRange n)).toFinset = hubs N := by
  ext x
  simp only [hits,List.mem_toFinset,List.mem_filter,List.mem_finRange,hubs,
    Finset.mem_filter,Finset.mem_univ,decide_eq_true_eq]

theorem hit_many (N : Input n) :
    many (hits N (List.finRange n)) = true ↔ 1 < (hubs N).card := by
  have h : (hits N (List.finRange n)).Nodup := (List.nodup_finRange n).filter _
  rw [many_iff,← hit_set N,List.toFinset_card_of_nodup h]

def route (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (xs : List (Fin n)) (s : Cells) :=
  if many xs then execute o N xs.toFinset M w s
  else match xs.head? with
    | none => MomentPacked.Cursor.execute o N M w s
    | some x => MomentJoint.run o N x M w s

theorem route_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    route o N M w (hits N (List.finRange n)) s = (plan o N M w).run s := by
  simp only [route,plan,hit_many,hit_set,first,findHub]
  split
  · rfl
  · cases (List.finRange n).find? (fun x => decide (degree N x = n-1)) <;> rfl

end DyadicRank.MomentSep.Marks
