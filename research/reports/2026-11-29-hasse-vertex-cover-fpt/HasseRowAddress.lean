import HasseMultiplier
import HasseBitAddress

/-! Form an address directly from unary row and column numbers.
Each row consumes one marker, adds the width to the address
and rewinds the width stack. The matrix stack stays untouched. -/
namespace HasseCounting.Stack.Row
open HasseCounting.Stack.Mul

def unary (n : ℕ) := List.replicate n true

theorem succ (n : ℕ) : unary (n+1) = true :: unary n := List.replicate_succ

variable {K L : Type} (row across reset scan : L)

def beginRow : Code (Wire K) L :=
  .take .factor fun
    | none => .jump scan
    | some _ => .jump across

def advance : Code (Wire K) L :=
  .take .operand fun
    | none => .jump reset
    | some _ => .put .acc true (.put .saved true (.jump across))

def resetWidth : Code (Wire K) L :=
  .take .saved fun
    | none => .jump row
    | some _ => .put .operand true (.jump reset)

variable [DecidableEq K] (p : Program (Wire K) L) (s : Store K) (t : List Bool)

def store (i n j u : ℕ) := mem s (unary i) (unary n) (unary j) (unary u) t

theorem advance_trace (code : p across = advance across reset)
    (i n j u : ℕ) :
    Trace p (some across) (store s t i n j u) (some reset)
      (store s t i 0 (j+n) (u+n)) (n+1) := by
  induction n generalizing j u with
  | zero =>
    refine .step ?_ .refl
    simp [store,unary,code,advance,execute,mem]
  | succ n ih =>
    rw [show j+(n+1) = j+1+n by omega,show u+(n+1) = u+1+n by omega]
    refine .step ?_ (ih (j+1) (u+1))
    simp [store,code,advance,execute,mem,succ]

theorem reset_trace (code : p reset = resetWidth row reset)
    (i n j u : ℕ) :
    Trace p (some reset) (store s t i n j u) (some row)
      (store s t i (n+u) j 0) (u+1) := by
  induction u generalizing n with
  | zero =>
    refine .step ?_ .refl
    simp [store,unary,code,resetWidth,execute,mem]
  | succ u ih =>
    rw [show n+(u+1) = n+1+u by omega]
    refine .step ?_ (ih (n+1))
    simp [store,code,resetWidth,execute,mem,succ]

theorem address_trace (go : p row = beginRow across scan)
    (advanceCode : p across = advance across reset)
    (resetCode : p reset = resetWidth row reset)
    (i n j : ℕ) :
    Trace p (some row) (store s t i n j 0) (some scan)
      (store s t 0 n (j+n*i) 0) (i*(2*n+3)+1) := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_mul]
    refine .step ?_ .refl
    simp [store,unary,go,beginRow,execute,mem]
  | succ i ih =>
    have a := advance_trace across reset p s t advanceCode i n j 0
    have b := reset_trace row reset p s t resetCode i 0 (j+n) n
    rw [zero_add] at a b
    have h := (a.append b).append (ih (j+n))
    rw [show j+n*(i+1) = j+n+n*i by rw [Nat.mul_succ]; omega,
      show (i+1)*(2*n+3)+1 = i*(2*n+3)+1+(n+1+(n+1))+1 by rw [Nat.succ_mul]; omega]
    refine .step ?_ h
    simp [store,go,beginRow,execute,mem,succ]

end HasseCounting.Stack.Row
