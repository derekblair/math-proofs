import URMDirectInput
import URMPeakNamed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Producer CodeGen.Roster CodeGen.Roster.Resident
open CodeGen.Emit.Feed.Peak KeyBits
variable {b : ℕ}

theorem depth_le (t : Tree b) : rightDepth t ≤ total (fun _ => 1) t := by
  induction t <;> simp only [rightDepth,total] <;> omega

/-- On the complementary edge and forget scans observe the table,
slots, copy interface and the key delivered at the callback. The
guard's own scratch remains outside this observation. -/
def guardCut (a : Returns.Head) (m : ℕ) (c : Tree b) :=
  Sequential.Serial.Ribbon.Spindle.cells a+b+tripCut 0 List.length (Sequential.Serial.Memory.Frame.marks b)
    (TableTape.pack (keys m c) ++ [])

theorem guardCut_le (a : Returns.Head) (m : ℕ) (c : Tree b) :
    guardCut a m c ≤ Sequential.Serial.Ribbon.Spindle.cells a + activeLimit b 0 := by
  have h := tripCut_le 0 (keyWidth b) List.length (keys m c) (rows_good m c)
    (Nat.zero_le _) (fun u hu => key_length u (rows_good m c u hu)) []
  have len := frameLimit_le _ (rows_good m c) (rows_length m c) []
  simp only [guardCut,activeLimit,loadLimit,List.length_nil] at h len ⊢
  omega

/-- The tables in this observation are determined by the decoded
tree. The waiting maximum comes from the same traversal that builds
the archive. Use an arbitrary child at the extra scan. -/
def snapshot (t m : ℕ) (xs f : List Bool) (u c : Tree (t+1)) (i j k high : ℕ) :=
  let h := (prefixed t xs f).val
  let s := (Slots.splitInput h).1
  let tape := fun v : Tree (t+1) => TableTape.pack (keys m v) ++ []
  let active := max (treeCut s.param i j tape u) (guardCut s.param m c)
  max (Slots.room (Slots.pause k (Slots.start h))) (Sequential.Serial.Ribbon.Spindle.cells s.source+high+active)

theorem snapshot_le (t m : ℕ) (xs f : List Bool) (u c : Tree (t+1)) (i j k high : ℕ)
    (fits : high ≤ rightDepth u*residentLimit (t+1) 0) :
    snapshot t m xs f u c i j k high ≤
      xs.length+f.length+(rightDepth u*residentLimit (t+1) 0+2*(t+1)+activeLimit (t+1) 0) := by
  let a : Returns.Head := ⟨tag t [],[]⟩
  have ha : a.live.length = t+1 := by simp only [a,tag_length,List.length_nil,add_zero]
  let tape := fun v : Tree (t+1) => TableTape.pack (keys m v) ++ []
  have tr := Resident.tree_le m a i j tape (fun _ => []) 0 (fun _ => rfl)
    (fun _ => le_rfl) ha u
  have more := guardCut_le a m c
  have start := Slots.split_space t xs f k
  simp only [snapshot,prefixed,Slots.split_eq,Slots.ready,Sequential.Serial.Ribbon.Spindle.cells,List.length_append,
    List.length_reverse,tag_length,List.length_nil,a,tape,activeLimit] at tr more ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.depth_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.guardCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.snapshot_le
