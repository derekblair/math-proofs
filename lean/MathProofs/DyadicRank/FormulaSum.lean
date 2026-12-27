import MathProofs.DyadicRank.Formula

/-! Put the running sum on the left of an addition. Its scratch bound
then depends on a single summand, independently of the list length. -/
noncomputable section
namespace DyadicRank.Tape.Formula
open Finset
variable {I V R : Type} [CommRing R]

def collect (f : V → Formula I) : List V → Formula I
  | [] => .lit 0
  | j::js => .node false (collect f js) (f j)

theorem value_collect (x : I → R) (f : V → Formula I) (js : List V) :
    value x (collect f js) = (js.map fun j => value x (f j)).sum := by
  induction js with
  | nil => simp [collect,value]
  | cons j js ih => simp [collect,value,ih,add_comm]

theorem size_collect (f : V → Formula I) (js : List V) :
    (collect f js).size = 1 + (js.map fun j => (f j).size + 1).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [collect,size,ih,List.map_cons,List.sum_cons]
    omega

def gather (s : Finset V) (f : V → Formula I) := collect f s.toList

theorem value_gather (x : I → R) (s : Finset V) (f : V → Formula I) :
    value x (gather s f) = ∑ j ∈ s, value x (f j) := by
  rw [gather,value_collect,sum_map_toList]

theorem size_gather (s : Finset V) (f : V → Formula I) :
    (gather s f).size = 1 + ∑ j ∈ s, ((f j).size + 1) := by
  rw [gather,size_collect,sum_map_toList]

theorem size_gather_le (s : Finset V) (f : V → Formula I) (d : ℕ)
    (h : ∀ j, (f j).size ≤ d) : (gather s f).size ≤ 1+s.card*(d+1) := by
  rw [size_gather]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j ∈ s, (d+1) := sum_le_sum fun j _ => Nat.succ_le_succ (h j)
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

theorem peak_gather (s : Finset V) (f : V → Formula I) (d : ℕ)
    (h : ∀ j, (f j).peak ≤ d) : (gather s f).peak ≤ d+1 := by
  suffices ∀ js, (collect f js).peak ≤ d+1 from this _
  intro js
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih => exact max_le ih (Nat.succ_le_succ (h j))

end DyadicRank.Tape.Formula
