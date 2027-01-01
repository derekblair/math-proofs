import URMDispatchSuffix
import URMTableChildRewind

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open KeyBits KeyBits.Canon Sequential
variable {b : ℕ}

/-- Observe the path tests on successive marked rows. Only a true
marker invokes a reader. The next call starts at its actual suffix. -/
def marked (b : ℕ) (copy : Bool) : List Bool → ℕ
  | [] => 0
  | false::_ => 0
  | true::xs =>
    let r := nextRow b copy xs
    r.2 + marked b copy r.1.value.rest
termination_by s => s.length
decreasing_by
  change (nextRow b copy xs).1.value.rest.length < (true::xs).length
  rw [nextRow_eq]
  exact Raw.fetch_shorter b xs

theorem marked_cons (u : State b) (hu : Good (labelOf u)) (copy : Bool) (s : List Bool) :
    marked b copy (true::(encodeKey u ++ s)) = 2*depth b + marked b copy s := by
  simp only [marked,nextRow_eq,Raw.fetch_key u hu]

theorem raw_pile (us : List (State b)) (ok : ∀ u ∈ us, Good (labelOf u)) (s : List Bool) :
    marked b false (pile us s).1 = us.length*(2*depth b) + marked b false s := by
  induction us generalizing s with
  | nil => simp only [pile,List.length_nil,zero_mul,zero_add]
  | cons u us ih =>
    have tail := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    simp only [pile,emit_spec,List.cons_append,tail,marked_cons u (ok u (by simp)),
      List.length_cons,Nat.succ_mul,add_assoc]

theorem child_pass (us : List (State b)) (ok : ∀ u ∈ us, Good u) (s : List Bool) :
    marked b true (pack us ++ s) = us.length*(2*depth b) := by
  induction us with
  | nil => simp only [pack,List.cons_append,marked,List.length_nil,zero_mul]
  | cons u us ih =>
    have head := Child.label_good u (ok u (by simp))
    have tail := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    rw [pack,List.cons_append,List.append_assoc,marked_cons u head,tail,List.length_cons,
      Nat.succ_mul,add_comm]

/-- The second pass sees the reversed child table, with no pending
suffix. The first keeps the caller's arbitrary unread bits. -/
theorem child_scan (us : List (State b)) (ok : ∀ u ∈ us, Good u) (s : List Bool) :
    marked b true (pack us ++ s) + marked b true (pack us.reverse ++ []) =
      us.length*(4*depth b) := by
  rw [child_pass us ok,child_pass us.reverse (fun u hu => ok u (List.mem_reverse.mp hu)),
    List.length_reverse]
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.marked_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.raw_pile
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.child_pass
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.child_scan
