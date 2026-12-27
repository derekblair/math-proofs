import HasseCellIndex

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Records
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {α : Type} {M : ℕ} (values : α → Fin M → ℤ)

/-- Offsets are listed in bank order (last block pushed first). -/
def bankValues (order : List α) := order.flatMap fun x => List.ofFn (values x)

theorem bankSize (order : List α) : (bankValues values order).length = order.length*M := by
  induction order with
  | nil => simp [bankValues]
  | cons x xs ih =>
    change (List.ofFn (values x) ++ bankValues values xs).length = _
    rw [List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem bankEntry (order : List α) (i : ℕ) (hi : i < order.length) (k : Fin M) :
    (bankValues values order)[i*M+k.val]'(block_lt hi k.isLt (bankSize values order)) =
      values order[i] k := by
  induction order generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    change (List.ofFn (values x) ++ bankValues values xs)[i*M+k.val]'_ = _
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp),List.getElem_ofFn]
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      have he : (j+1)*M+k.val = M+(j*M+k.val) := by rw [Nat.succ_mul]; omega
      simp only [he,List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn,Nat.add_sub_cancel_left]
      exact ih j hj

theorem readRanked_exact [DecidableEq α] {other : Bool} {s : Store Reg} {W : ℕ}
    {older : List ℤ} (order : List α) (x : α) (hx : x ∈ order) (k : Fin M)
    (h : BlockReady other s M W (order.idxOf x) k.val (bankValues values order) older) :
    Runs (.seq cellIndex (readFlow (cellsOn other))) s
      (s[work 27 ↦ []][total ↦ enc W (values x k) ++ s total])
      (Layout.mulUCost (order.idxOf x) M + readCost (order.idxOf x*M+k.val) W) := by
  have hi := List.idxOf_lt_length_iff.mpr hx
  have run := h.readBlock_exact hi k.isLt (bankSize values order)
  rw [List.get_eq_getElem,bankEntry values order _ hi k,List.getElem_idxOf hi] at run
  exact run

theorem readRanked [DecidableEq α] {other : Bool} {s : Store Reg} {W : ℕ}
    {older : List ℤ} (order : List α) (x : α) (hx : x ∈ order) (k : Fin M)
    (h : BlockReady other s M W (order.idxOf x) k.val (bankValues values order) older) :
    RunsLE (.seq cellIndex (readFlow (cellsOn other))) s
      (s[work 27 ↦ []][total ↦ enc W (values x k) ++ s total])
      (Layout.mulUCost (order.idxOf x) M + readCost (order.idxOf x*M+k.val) W) :=
  (readRanked_exact values order x hx k h).le le_rfl

end HasseCounting.Stack.SampleSweep
