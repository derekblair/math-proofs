import URMRibbonLaunch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks marks_succ)

/-- Fill a suffix with zeros by consuming a unary timer. -/
def fill : List Bool → List Bool → List Bool
  | [], xs => xs
  | _::ds, xs => fill ds (false::xs)

theorem pad_right (d : ℕ) (xs : List Bool) :
    Pulse.pad d (false::xs) = false::Pulse.pad d xs := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Pulse.pad,ih]

theorem fill_eq (d : ℕ) (xs : List Bool) : fill (marks d) xs = Pulse.pad d xs := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih => rw [marks_succ d,fill,ih,pad_right] <;> rfl

theorem zero_bits (d : ℕ) : List.ofFn (zero d) = Pulse.pad d [] := by
  induction d with
  | zero => simp [Pulse.pad]
  | succ d ih =>
    rw [List.ofFn_succ,Pulse.pad,← ih] <;> rfl

theorem bias_bits (n : ℕ) (tail : List Bool) :
    List.ofFn (biased n 0) ++ tail = Pulse.pad n (true::tail) := by
  have e (k : ℕ) : biased k 0 = digits (k+1) (2^k) := by simp [biased]
  rw [e]
  induction n with
  | zero => simp [List.ofFn_succ,digits,Pulse.pad]
  | succ n ih =>
    have low : decide ((2:ℕ)^(n+1) % 2 = 1) = false := by
      rw [pow_succ]
      simp
    have half : (2:ℕ)^(n+1) / 2 = 2^n := by rw [pow_succ]; omega
    rw [List.ofFn_succ,digits]
    simp only [Fin.cases_zero,Fin.cases_succ,low,half,List.cons_append,ih,Pulse.pad]

theorem disabled_bits (n m : ℕ) :
    record (cellLayout n m) ⟨false,loadValue n (0,0)⟩ =
      Pulse.pad (n+1) (true::Pulse.pad (width m) []) := by
  rw [← cell_record,Linker.load_zero]
  simp only [splitCell,List.singleton_append,zero_bits,bias_bits,Pulse.pad]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.pad_right
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.fill_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.zero_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bias_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.disabled_bits
