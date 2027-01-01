import HasseProbeTransfer

/-! Recover the twelve integer fields used by the native checker from
six actual lists. On the two marked tapes height exceeds the zero
prefix by one. The other four consist entirely of zeros. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer

def prefixZeros : List Bool → ℕ
  | false :: xs => prefixZeros xs + 1
  | _ => 0

def pair (xs : List Bool) := [xs.length,prefixZeros xs]

def fields (s : File) :=
  pair s.factor ++ pair s.operand ++ pair s.acc ++ pair s.saved ++ pair s.result ++ pair s.quotient

def shape (w i phase c : ℕ) :=
  let f := w-i-1
  let h := if phase%2 = 0 then w-c else c
  let t := w-h
  let q := i + if phase = 0 then 0 else 1
  [f,f-1,h,h,h,h,t,t-1,t,t,q,q]

private theorem length_prefix (n : ℕ) (xs : List Bool) :
    prefixZeros (zeros n ++ xs) = prefixZeros xs + n := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    rw [show zeros (n+1) = false :: zeros n from List.replicate_succ,
      List.cons_append,prefixZeros,ih,Nat.add_assoc]

private theorem plain (n : ℕ) : pair (zeros n) = [n,n] := by
  have h := length_prefix n []
  rw [List.append_nil,show prefixZeros [] = 0 by rfl,Nat.zero_add] at h
  rw [pair,h,zeros,List.length_replicate]

private theorem mark (n : ℕ) (h : 0 < n) : pair (marked n) = [n,n-1] := by
  rw [pair,marked,length_prefix,show prefixZeros [true] = 0 by rfl,Nat.zero_add,List.length_append,
    zeros,List.length_replicate,List.length_singleton,Nat.sub_add_cancel h]

theorem fields_live (w i phase c : ℕ) (row : i+1 < w) (lo : 0 < c) (hi : c < w) :
    fields (live w i phase c) = shape w i phase c := by
  have tail : 0 < w-(if phase%2 = 0 then w-c else c) := by split <;> omega
  simp only [live,fields,shape,plain,mark (w-i-1) (by omega),mark _ tail]
  rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer
