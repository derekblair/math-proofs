import URMHeaderLoop
import URMDirectSetupClock
import URMFrameDepth

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Returns (Head putBit)
open Sequential.Serial.Memory.Frame (digitsNeeded halve_digits)
open Linker.Allocation.Stamp (placed placed_one placed_append)

def save (n : ℕ) (a : Head) := placed (Setup.word n).live.reverse a

theorem save_last (n : ℕ) (a : Head) (stop : n/2 = 0) :
    save n a = putBit (decide (n%2 = 1)) a := by
  have e : n = 0 ∨ n = 1 := by omega
  rcases e with rfl | rfl <;>
    simp [save,Setup.word,digits,List.ofFn_succ,placed_one]

theorem width_more (n : ℕ) (go : n/2 ≠ 0) :
    Nat.log 2 n + 1 = (Nat.log 2 (n/2) + 1) + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    simpa only [digitsNeeded,if_neg go,if_neg (Nat.succ_ne_zero n)] using halve_digits n

theorem word_more (n : ℕ) (go : n/2 ≠ 0) :
    (Setup.word n).live = decide (n%2 = 1) :: (Setup.word (n/2)).live := by
  unfold Setup.word
  rw [width_more n go]
  simp only [digits,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ]

theorem save_more (n : ℕ) (a : Head) (go : n/2 ≠ 0) :
    save n a = save (n/2) (putBit (decide (n%2 = 1)) a) := by
  simp only [save,word_more n go,List.reverse_cons,placed_one,placed_append]

theorem save_size (n : ℕ) (a : Head) :
    let z := save n a
    z.live = (Setup.word n).live.reverse ++ a.live ∧
      Sequential.Serial.Ribbon.Spindle.cells z =
        max (Sequential.Serial.Ribbon.Spindle.cells a) (Nat.log 2 n+1+a.live.length) := by
  refine ⟨rfl,?_⟩
  simp only [save,placed,Sequential.Serial.Ribbon.Spindle.cells,List.length_append,
    List.length_drop,List.length_reverse,Setup.word,List.length_ofFn]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.save_last
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.width_more
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.word_more
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.save_more
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.save_size
