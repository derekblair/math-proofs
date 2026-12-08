import Haar319RowPilot
import Haar319Bidiagonal
import Haar319ResidueCast
import Mathlib.Tactic

namespace Haar319Matrix

def firstRow (A : Sq 7 F251) : Array Nat :=
  Array.ofFn (fun j : Fin 7 => (A 0 j.succ).val)

theorem firstRow_size (A : Sq 7 F251) : (firstRow A).size = 7 := by
  simp [firstRow]

theorem firstRow_entry (A : Sq 7 F251) (j : Fin 7) :
    (firstRow A)[j.val]! = (A 0 j.succ).val := by
  have h : j.val < (firstRow A).size := by rw [firstRow_size]; exact j.isLt
  rw [getElem!_pos (firstRow A) j.val h]
  simp [firstRow]

theorem rowMove_size (pos : Bool) (c : Nat) (a : Array Nat) :
    (Haar319Row.rowMove pos c a).size = a.size := by
  by_cases hc : c = 0
  · simp [Haar319Row.rowMove,hc]
  · simp [Haar319Row.rowMove,hc,List.range'_succ]

set_option maxHeartbeats 4000000 in
theorem rowMove_cell (pos : Bool) (c : Nat) (a : Array Nat)
    (hc : c ≠ 0) (ha : a.size = 7) (j : Fin 7) :
    (Haar319Row.rowMove pos c a)[j.val]! =
      let w := if c = 1 then 1 else Haar319Row.ws[j.val]!
      let prev := if j.val = 0 then 1 else
        (if pos then a else Haar319Row.rowMove pos c a)[j.val-1]!
      let d := prev*w%251
      if pos then (a[j.val]!+d)%251 else (a[j.val]!+251-d)%251 := by
  fin_cases j <;> cases pos <;>
    simp [Haar319Row.rowMove, Haar319Row.modp, hc, ha, List.range'_succ, getElem!_def]

#print axioms firstRow_entry
#print axioms rowMove_cell
end Haar319Matrix
