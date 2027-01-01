import URMRawPlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

/-- A duplicated suffix costs only the stop tests on the
assembled lengths. No canonicality assumption about the bits. -/
theorem fetch_length {α : Type} {d : ℕ} (p : Layout α d) (xs : List Bool) :
    (fetch p xs).rest.length = xs.length-d := by
  change (pull d xs).rest.length = xs.length-d
  clear p
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    simp only [pull,ih,List.length_tail]
    omega

theorem code_length (n m r : ℕ) (t b : List Bool) :
    (executeList n m b t r).rest.length = t.length-codeBits n m r := by
  induction r with
  | zero => rfl
  | succ j ih =>
    simp only [executeList,advance,fetch_length,ih,codeBits]
    omega

theorem suffix_length (n m r : ℕ) (t b : List Bool) :
    (playBits (kit n m r) t b).rest.length = t.length-tapeBits n m r := by
  simp only [playBits_eq,evaluate,fetch_length,code_length,tapeBits]
  omega

theorem no_suffix {n m r : ℕ} (t b : List Bool) (len : t.length = tapeBits n m r) :
    (playBits (kit n m r) t b).rest = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [suffix_length,len,Nat.sub_self]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.fetch_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.code_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.suffix_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.no_suffix
