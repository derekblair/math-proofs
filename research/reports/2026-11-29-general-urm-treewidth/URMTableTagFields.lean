import URMTableTagWriter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
open KeyBits KeyBits.Canon
variable {b : ℕ}

/-- Use the same bus width as the row fields. For producer rows
this is the fixed depth at capacity b. -/
def fields (u v : ℕ) (xs : List Bool) (b : ℕ) : Raw.Meter (List Bool) :=
  let d := fieldWidth b u v
  frame (digits d u) (digits d v) xs

theorem fields_eq (u v : ℕ) (xs : List Bool) (b : ℕ) :
    fields u v xs b = ⟨tag u (tag v xs),5*fieldWidth b u v*((u+1)+(v+1)),(u+1)+(v+1)⟩ := by
  have cap := field_capacity b u v
  exact frame_eq (d := fieldWidth b u v) (u := u) (v := v) (by omega) (by omega) xs

def raw (u : State b) :=
  fields u.1 u.2.1 (List.ofFn (payload u).bits) b

def cost (p : Payload b) := 5*fieldWidth b p.privateCount p.edgeCount*tagChecks p

theorem raw_eq (u : State b) :
    raw u = ⟨encodeKey u,cost (payload u),tagChecks (payload u)⟩ :=
  fields_eq u.1 u.2.1 (List.ofFn (payload u).bits) b

/-- The inner counter is the existing normalization price. The
outer counters isolate the regenerated tags, even on duplicates. -/
def normalized (p : Payload b) : Raw.Meter (Output (List Bool)) :=
  let k := normalize b p.privateCount p.edgeCount p.bits
  let z := fields p.privateCount p.edgeCount (List.ofFn k.value) b
  ⟨⟨z.value,k.gates⟩,z.gates,z.tests⟩

theorem normalized_eq (p : Payload b) :
    normalized p = ⟨render p,cost p,tagChecks p⟩ := by
  simp only [normalized,fields_eq,render,writeKey,cost,tagChecks]

theorem same_charge (u : State b) :
    (raw u).gates = (normalized (payload u)).gates ∧
    (raw u).tests = (normalized (payload u)).tests := by
  rw [raw_eq,normalized_eq] <;> exact ⟨rfl,rfl⟩

def count (us : List (State b)) := (us.map (fun u => tagChecks (payload u))).sum

theorem count_cons (u : State b) (us : List (State b)) :
    count (u::us) = tagChecks (payload u) + count us := by
  simp only [count,List.map_cons,List.sum_cons]

theorem count_append (us vs : List (State b)) :
    count (us ++ vs) = count us + count vs := by
  simp only [count,List.map_append,List.sum_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.fields_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.raw_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.normalized_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.same_charge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.count_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.count_append
