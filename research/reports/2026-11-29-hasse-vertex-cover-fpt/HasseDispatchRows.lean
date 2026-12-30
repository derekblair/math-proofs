import HasseProbeTransfer
import HasseSignedDivide

/-! Reach the complete six-tape file from the factor dispatch, including
the two marked suffixes. The seventh register stays empty. The three
steps between adjacent scan interiors account for both edge columns
and the intervening failed pop, in execution order. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Routines Transfer
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pc (x : DivState) : Option (DivPhase ⊕ Unit) := some (.inl (.run false false x))

def scanPC : ℕ → DivState
  | 0 => .test false false false
  | 1 => .back false false
  | 2 => .sub false false false
  | _ => .rewind

def registers (s : File) :=
  Routines.alu [] s.operand s.acc s.factor s.saved s.result s.quotient

/-- Here w counts the padding bits. The width including the low bit is w+1. -/
def ready (w i : ℕ) :=
  Routines.alu [] (true :: zeros w) (zeros (w+1)) (marked (w+1-i)) [] [] (zeros i)

def inside (w i p c : ℕ) := registers (live (w+1) i p c)

private theorem more {i : DivState} {s t : Store Alu} {l : Option (DivPhase ⊕ Unit)} {n : ℕ}
    (h : Trace divPass.prog (execute (divPass (.run false false i)) s).1
      (execute (divPass (.run false false i)) s).2 l t n) :
    Trace divPass.prog (pc i) s l t (n+1) :=
  .step rfl h

private theorem z (n : ℕ) : zeros (n+1) = false :: zeros n := List.replicate_succ

private theorem m (n : ℕ) : marked (n+1) = zeros n ++ [true] := by
  rw [marked,Nat.add_sub_cancel]

private theorem step {p : ℕ} {s t : File} (valid : p < 4) (move : Step p s t) :
    Trace divPass.prog (pc (scanPC p)) (registers s) (pc (scanPC p)) (registers t) 1 := by
  cases move <;> interval_cases p <;> first
    | omega
    | (apply more
       simp [registers,scanPC,divPass,Div.compareCode,Div.subtractCode,Mul.restore,
         execute,Div.choose,sumBit,carry]
       exact .refl)

theorem columns {p n : ℕ} {s t : File} (valid : p < 4) (path : Run p n s t) :
    Trace divPass.prog (pc (scanPC p)) (registers s) (pc (scanPC p)) (registers t) n := by
  induction path with
  | nil => exact .refl
  | @next n _ _ _ _ move ih =>
    rw [Nat.add_comm n 1]
    exact ih.append (step valid move)

private theorem enter (w i : ℕ) (row : i < w) :
    Trace divPass.prog (pc .start) (ready w i) (pc (scanPC 0)) (inside w i 0 1) 2 := by
  have e : w+1-i = (w-i-1)+1+1 := by omega
  have h : w+1-i-1 = w-i := by omega
  simp only [ready,inside,registers,live,show 0%2 = 0 by rfl,↓reduceIte,
    Nat.add_sub_cancel,show w+1-w = 1 by omega,Nat.add_zero,h]
  rw [e,m,z (w-i-1),List.cons_append,z w,m 0,z 0,show w-i = w-i-1+1 by omega,m]
  apply more
  simp [divPass,Div.dispatch,execute]
  apply more
  simp [divPass,Div.compareCode,execute,Div.choose,zeros]
  exact .refl

private theorem crossing (v i p : ℕ) (phase : p < 3) :
    Trace divPass.prog (pc (scanPC p)) (inside (v+1) i p (v+1))
      (pc (scanPC (p+1))) (inside (v+1) i (p+1) 1) 3 := by
  interval_cases p <;>
    simp [inside,registers,live,scanPC,show v+1+1-(v+1) = 1 by omega,
      show v+1+1-1 = v+1 by omega,m,zeros] <;>
    (apply more
     simp [divPass,Div.compareCode,Div.subtractCode,Mul.restore,execute,Div.choose,
       sumBit,carry,List.replicate_succ]
     apply more
     simp [divPass,Div.compareCode,Div.subtractCode,Mul.restore,execute,
       Div.choose,sumBit,carry]
     apply more
     simp [divPass,Div.subtractCode,Mul.restore,execute,sumBit,carry]
     exact .refl)

private theorem leave (w i : ℕ) :
    Trace divPass.prog (pc (scanPC 3)) (inside w i 3 w) (pc .start) (ready w (i+1)) 2 := by
  simp [inside,registers,live,scanPC,ready,show w+1-w = 1 by omega,
    show w+1-i-1 = w+1-(i+1) by omega,m,zeros]
  apply more
  simp [divPass,Mul.restore,execute]
  apply more
  simp [divPass,Mul.restore,execute]
  exact .refl

private theorem part (w i p c : ℕ) (row : i < w) (phase : p < 4) (lo : 0 < c) (hi : c ≤ w) :
    Trace divPass.prog (pc .start) (ready w i) (pc (scanPC p)) (inside w i p c)
      (1+p*(w+2)+c) := by
  have run := columns phase (transfer (w+1) i p 1 (c-1) (by decide) (by omega))
  rw [show 1+(c-1) = c by omega] at run
  suffices h : Trace divPass.prog (pc .start) (ready w i) (pc (scanPC p))
      (inside w i p 1) (1+p*(w+2)+1) by
    rw [show 1+p*(w+2)+c = c-1+(1+p*(w+2)+1) by omega]
    exact h.append run
  clear run
  induction p with
  | zero => rw [Nat.zero_mul]; exact enter w i row
  | succ p ih =>
    have prev := ih (by omega)
    have endScan := columns (show p < 4 by omega)
      (transfer (w+1) i p 1 (w-1) (by decide) (by omega))
    rw [show 1+(w-1) = w by omega] at endScan
    have cross : Trace divPass.prog (pc (scanPC p)) (inside w i p w)
        (pc (scanPC (p+1))) (inside w i (p+1) 1) 3 := by
      cases w with
      | zero => omega
      | succ v => exact crossing v i p (by omega)
    rw [Nat.succ_mul,show 1+(p*(w+2)+(w+2))+1 = 3+(w-1+(1+p*(w+2)+1)) by omega]
    exact (prev.append endScan).append cross

theorem rows (w i : ℕ) (row : i ≤ w) :
    Trace divPass.prog (pc .start) (ready w 0) (pc .start) (ready w i) (i*(4*(w+1)+5)) := by
  induction i with
  | zero => rw [Nat.zero_mul]; exact .refl
  | succ i ih =>
    have path := (part w i 3 w row (by decide) (by omega) (by omega)).append (leave w i)
    rw [Nat.succ_mul,show i*(4*(w+1)+5)+(4*(w+1)+5) =
      2+(1+3*(w+2)+w)+i*(4*(w+1)+5) by omega]
    exact (ih (by omega)).append path

theorem column_trace (w i p c : ℕ) (row : i < w) (phase : p < 4) (lo : 0 < c) (hi : c ≤ w) :
    Trace divPass.prog (pc .start) (ready w 0) (pc (scanPC p)) (inside w i p c)
      (i*(4*(w+1)+5)+1+p*(w+2)+c) := by
  rw [show i*(4*(w+1)+5)+1+p*(w+2)+c = 1+p*(w+2)+c+i*(4*(w+1)+5) by omega]
  exact (rows w i row.le).append (part w i p c row phase lo hi)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
