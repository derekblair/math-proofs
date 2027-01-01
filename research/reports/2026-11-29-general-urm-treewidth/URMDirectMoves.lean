import URMDirectPark
import URMPeakTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Producer CodeGen.Roster.Resident CodeGen.Emit.Feed.Peak
variable {b : ℕ}

/-- Observe both turns of a waiting table. The first writes above
the old stack. The second reads through the new stop, retaining
the right result. Both keep the unused slot tape. -/
def moveCut (b : ℕ) (ls rs held s : List Bool) :=
  let slots := Sequential.Serial.Memory.Frame.marks b
  b + max (passCut 0 (fun _ => 0) slots ls (false::s))
    (rs.length + passCut 0 (fun _ => 0) slots held [false])

/-- The old stack occurs once per pass, on opposite sides of
the transfer. Only the left table needs a copy interface. -/
theorem moveCut_frames {us vs : List (State b)} (l : Source us) (r : Source vs)
    (good : ∀ u ∈ us, Good u) (held s : List Bool)
    (eq : held = TableTape.pack us.reverse ++ s) :
    moveCut b l.val.val r.val.val held s ≤
      s.length+b+frameLimit b l.val.val.length+r.val.val.length := by
  have out := passCut_le 0 0 (fun _ => 0) us good le_rfl (fun _ _ => le_rfl) [] (false::s)
  have back := passCut_le 0 0 (fun _ => 0) us.reverse
    (fun u hu => good u (List.mem_reverse.mp hu)) le_rfl (fun _ _ => le_rfl) s [false]
  simp only [moveCut,source_eq l,source_eq r,eq,frameLimit,List.length_append,
    List.length_nil,List.length_cons,(TableTape.reverse_prices us).1] at out back ⊢
  omega

theorem moveCut_le (m : ℕ) (l r : Tree b) (ls : Source (keys m l)) (rs : Source (keys m r))
    (held s : List Bool) (eq : held = TableTape.pack (keys m l).reverse ++ s) :
    moveCut b ls.val.val rs.val.val held s ≤ s.length + activeLimit b 0 := by
  have cut := moveCut_frames ls rs (rows_good m l) held s eq
  have left := frameLimit_le _ (rows_good m l) (rows_length m l) []
  have right := frameLimit_le _ (rows_good m r) (rows_length m r) []
  rw [source_eq ls,source_eq rs] at cut ⊢
  simp only [activeLimit,frameLimit,List.length_nil] at left right cut ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.moveCut_frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.moveCut_le
