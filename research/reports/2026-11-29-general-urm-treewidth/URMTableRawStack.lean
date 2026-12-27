import URMTableWordPrice
import URMTableRawFetch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits KeyBits.Canon Linker.Producer Sequential URMChoice
variable {b : ℕ}

/-- The inner accumulator includes insertion probes. The two new
counters charge each popped record, including repeated rows. -/
def drain (b : ℕ) : List Bool → Meter WordRun → Meter WordRun
  | [], a => a
  | false::_, a => ⟨wordStop a.value,a.gates,a.tests⟩
  | true::xs, a =>
    let z := Raw.fetch b xs
    let p := z.value
    drain b p.rest ⟨wordAccept p.value (p.reads+1) a.value,a.gates+z.gates,a.tests+z.tests⟩
termination_by xs _ => xs.length
decreasing_by exact Raw.fetch_shorter b xs

def stack (b : ℕ) (w : List Bool × ℕ) : Meter WordRun :=
  let z := drain b w.1 ⟨⟨⟨[false],0,2,0⟩,0⟩,0,0⟩
  let a := z.value.value
  ⟨⟨⟨a.value,a.gates,w.2+a.traffic,a.control⟩,z.value.gates⟩,z.gates,z.tests⟩

/-- Push in emission order, then start the pending work with
the result of the right fold and both charges already added. -/
theorem drain_pile (xs : List (State b)) (good : ∀ u ∈ xs, Good (labelOf u))
    (s : List Bool) (a : Meter WordRun) :
    drain b (pile xs s).1 a =
      drain b s ⟨xs.foldr (fun u => wordAccept (payload u) ((encodeKey u).length+1)) a.value,
        a.gates+(xs.map gates).sum,a.tests+(xs.map carries).sum⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih =>
    have head := good u (by simp)
    have rest : ∀ v ∈ us, Good (labelOf v) :=
      fun v hv => good v (List.mem_cons_of_mem _ hv)
    simp only [pile,emit_spec,List.cons_append,ih rest,List.foldr_cons,List.map_cons,List.sum_cons]
    rw [drain,Raw.fetch_key u head]
    simp only [add_assoc,add_comm (gates u),add_comm (carries u)]

theorem stack_eq (xs : List (State b)) (good : ∀ u ∈ xs, Good (labelOf u)) :
    stack b (pile xs [false]) =
      ⟨wordStack b (pile xs [false]),(xs.map gates).sum,(xs.map carries).sum⟩ := by
  simp only [stack,wordStack,Raw.drain_pile xs good,drainWith_pile,zero_add]
  rw [drain,drainWith] <;> rfl

theorem labels_good (m : ℕ) (t : Tree b) : ∀ u ∈ rawStates m t, Good (labelOf u) := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  let X := (base m : Word m)
  have good : Sound (mapKeys labelOf (rawRows X t)) := by
    rw [incoming_labels]
    exact incoming_good X t
  exact good (labelOf p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)

def nodeCost (m : ℕ) (t : Tree b) := ((rawStates m t).map gates).sum
def nodeTests (m : ℕ) (t : Tree b) := ((rawStates m t).map carries).sum

theorem stack_raw (m : ℕ) (t : Tree b) :
    stack b (pile (rawStates m t) [false]) =
      ⟨⟨gatherTape (rawStates m t),nodeWidth m t⟩,nodeCost m t,nodeTests m t⟩ := by
  rw [stack_eq _ (labels_good m t),wordStack_raw] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.drain_pile
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.stack_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.labels_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.stack_raw
