import URMTableLive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Producer
variable {b : ℕ}

/-- Stop just after the marker and any prefix of the unmarked key.
The unread bits start at the very next position, even inside a tag. -/
theorem probeFrame_resume (v : State b) (front back tail : List Bool)
    (part : front ++ back = encodeKey v) (s : ProbeState) :
    probeFrame b (encodeKey v ++ tail) s =
      (tail,back.foldl probeBit (front.foldl probeBit s)) := by
  rw [probeFrame_key,← part,List.foldl_append]

/-- At this split the saved query and its unread suffix occupy the
original query length. All table bits are either still unread or
already in table scratch. A trailing table can be included in rest. -/
theorem probe_room (key held front rest : List Bool) :
    let z := front.foldl probeBit ⟨key,[],false,true::held,0⟩
    z.saved.length + z.key.length = key.length ∧
    z.held.length + rest.length = held.length + (true::(front ++ rest)).length := by
  have q := probe_partition front ⟨key,[],false,true::held,0⟩
  have h := (probe_saved front ⟨key,[],false,true::held,0⟩).1
  constructor
  · simpa only [List.reverse_nil,List.nil_append,List.length_append,List.length_reverse]
      using congrArg List.length q
  · simp only [h,List.length_append,List.length_reverse,List.length_cons]
    omega

/-- The full stack allowance applies after every bit, including
the portion of a longer record beyond an exhausted query. -/
theorem active_probe_space (m : ℕ) (t : Tree b) (xs ys : List (State b)) (u : State b)
    (eq : (xs ++ [u]) ++ ys = rawStates m t) (vs ws : List (State b)) (v : State b)
    (rows : vs ++ (v::ws) = (distinctRows ys).value) (front back : List Bool)
    (part : front ++ back = encodeKey v) :
    let key := encodeKey (labelOf u)
    let held := (saved (labelOf u) vs ⟨[],0,0,0⟩).value
    let z := front.foldl probeBit ⟨key,[],false,true::held,0⟩
    (pile xs [false]).1.length + (z.saved.length + z.key.length + 1) +
      z.held.length + (back ++ pack ws).length ≤ 2 + attempts b * (1 + keyWidth b) := by
  have bound := active_space m t xs ys u eq vs (v::ws) rows
  obtain ⟨q,h⟩ := probe_room (encodeKey (labelOf u))
    (saved (labelOf u) vs ⟨[],0,0,0⟩).value front (back ++ pack ws)
  rw [pack,← part,List.append_assoc] at bound
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFrame_resume
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.active_probe_space
