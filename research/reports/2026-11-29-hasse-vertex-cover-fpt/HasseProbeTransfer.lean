import Mathlib.Data.List.Basic

/-! The zero-control part of a unit division, in native tape order.
The two unmodified tapes are included. The buried one on the saved
tape must stay below the scanned region even on a reverse pass. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer

structure File where
  factor : List Bool
  operand : List Bool
  acc : List Bool
  saved : List Bool
  result : List Bool
  quotient : List Bool

def zeros (n : ℕ) := List.replicate n false
def marked (n : ℕ) := zeros (n-1) ++ [true]

def live (w i phase col : ℕ) : File :=
  let h := if phase%2 = 0 then w-col else col
  let t := w-h
  ⟨marked (w-i-1), zeros h, zeros h, marked t, zeros t,
    zeros (i + if phase = 0 then 0 else 1)⟩

/-- One successful column reads two zeros, then writes two zeros.
The direction is fixed for the entire scan. -/
inductive Step (phase : ℕ) : File → File → Prop
  | forward (e : phase%2 = 0) (f a b c d q : List Bool) :
    Step phase ⟨f,false::a,false::b,c,d,q⟩ ⟨f,a,b,false::c,false::d,q⟩
  | reverse (e : phase%2 ≠ 0) (f a b c d q : List Bool) :
    Step phase ⟨f,a,b,false::c,false::d,q⟩ ⟨f,false::a,false::b,c,d,q⟩

inductive Run (phase : ℕ) : ℕ → File → File → Prop
  | nil (s : File) : Run phase 0 s s
  | next {n : ℕ} {s t u : File} : Run phase n s t → Step phase t u → Run phase (n+1) s u

private theorem push (n : ℕ) : zeros (n+1) = false :: zeros n :=
  List.replicate_succ

private theorem keep (n : ℕ) (h : 0 < n) : marked (n+1) = false :: marked n := by
  cases n with
  | zero => contradiction
  | succ n => simp only [marked,Nat.add_sub_cancel,push,List.cons_append]

theorem column (w i phase c : ℕ) (lo : 0 < c) (hi : c+1 < w) :
    Step phase (live w i phase c) (live w i phase (c+1)) := by
  have sub : w-c = w-(c+1)+1 := by omega
  by_cases e : phase%2 = 0
  · simp only [live,ite_eq_left e,show w-(w-c) = c by omega,
      show w-(w-(c+1)) = c+1 by omega]
    rw [sub,push,push c,keep c lo]
    exact .forward e _ _ _ _ _ _
  · simp only [live,ite_eq_right e,sub,push,keep (w-(c+1)) (by omega)]
    exact .reverse e _ _ _ _ _ _

theorem transfer (w i phase c n : ℕ) (lo : 0 < c) (hi : c+n < w) :
    Run phase n (live w i phase c) (live w i phase (c+n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .next (ih (by omega)) (column w i phase (c+n) (by omega) hi)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer
