import URMTableInsert

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Linker.Producer Sequential
variable {b : ℕ}

/-- Push raw records in emission order, without normalizing or
discarding repeated keys. The separate action tape keeps this order. -/
def pile : List (State b) → List Bool → List Bool × ℕ
  | [], s => (s,0)
  | u::us, s =>
    let w := emit s (true::encodeKey u)
    let t := pile us w.1
    (t.1,t.2+w.2)

theorem pile_writes (xs : List (State b)) (s t : List Bool) :
    (pile xs s).2 = (pile xs t).2 := by
  induction xs generalizing s t with
  | nil => rfl
  | cons u us ih =>
    simp only [pile,emit_spec]
    rw [ih _ ((true::encodeKey u) ++ t)]

/-- Render directly from the fetched payload. The table used in the
next iteration is exactly the bit string returned by insertion. -/
def accept (p : Payload b) (reads : ℕ) (a : Tally (List Bool)) : Tally (List Bool) :=
  let k := render p
  let z := place b k.value a.value
  ⟨z.value,a.gates+k.gates+z.gates,a.traffic+reads+z.traffic,
    a.control+(tagChecks p+1)+z.control⟩

def drain (b : ℕ) : List Bool → Tally (List Bool) → Tally (List Bool)
  | [], a => a
  | false::_, a => ⟨a.value,a.gates,a.traffic+1,a.control+1⟩
  | true::xs, a =>
    let h := (payloadField b).read xs
    drain b h.rest (accept h.value (h.reads+1) a)
termination_by xs _ => xs.length
decreasing_by exact fetch_shorter b xs

def popRow (u : State b) := accept (payload u) ((encodeKey u).length+1)

/-- The stack may already have pending work. Draining all newly
pushed records first implements the right fold with no row count. -/
theorem drain_pile (xs : List (State b)) (s : List Bool) (a : Tally (List Bool)) :
    drain b (pile xs s).1 a = drain b s (xs.foldr popRow a) := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih =>
    simp only [pile,emit_spec,List.cons_append,ih,List.foldr_cons]
    rw [drain,fetch_key] <;> rfl

/-- Write one stop on each of the two stacks. Only the raw stop
is popped here. The representative stop remains available to parents. -/
def gatherTape (xs : List (State b)) : Tally (List Bool) :=
  let w := pile xs [false]
  let z := drain b w.1 ⟨[false],0,2,0⟩
  ⟨z.value,z.gates,w.2+z.traffic,z.control⟩

theorem gather_nil (b : ℕ) :
    gatherTape ([] : List (State b)) = ⟨[false],0,3,1⟩ := by
  simp only [gatherTape,pile,drain] <;> rfl

theorem gather_cons (u : State b) (us : List (State b)) :
    gatherTape (u::us) =
      let a := gatherTape us
      let z := place b (encodeKey (labelOf u)) a.value
      let d := (encodeKey u).length+1
      ⟨z.value,a.gates+costOf (labelOf u)+z.gates,a.traffic+(d+d)+z.traffic,
        a.control+(tagChecks (payload u)+1)+z.control⟩ := by
  simp only [gatherTape,drain_pile,drain,List.foldr_cons,popRow,accept,render_spec]
  simp only [pile,emit_spec,List.length_cons]
  rw [pile_writes us _ [false]]
  congr 1 <;> omega

/-- The list collector is used only to state and prove the result.
Its canonicalization and comparison gate charges are unchanged. -/
theorem gather_eq (xs : List (State b)) :
    (gatherTape xs).value = pack (distinctRows xs).value ∧
    (gatherTape xs).gates = (distinctRows xs).gates := by
  induction xs with
  | nil => rw [gather_nil]; exact ⟨rfl,rfl⟩
  | cons u us ih =>
    have h := place_eq (labelOf u) (distinctRows us).value []
    simp only [List.append_nil] at h
    simp only [gather_cons,distinctRows,representative_spec,ih.1,ih.2,h.1,h.2] <;>
      exact ⟨rfl,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pile_writes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.drain_pile
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_nil
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_eq
