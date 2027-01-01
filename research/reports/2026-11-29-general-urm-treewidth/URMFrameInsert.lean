import URMFrameProbe
import URMTableWordStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type}

def install (bs key xs : List Bool) :=
  let z := stageQuery key
  search bs z.value xs ⟨[],0,z.traffic,z.control⟩

theorem install_eq (u : Program.State b) (xs : Rows (Program.State b) R) (good : Sound xs) :
    install (marks b) (encodeKey u) (TableTape.pack (xs.map Prod.fst)) =
      ⟨marks b,TableTape.place b (encodeKey u) (TableTape.pack (xs.map Prod.fst)),probeSum payment u xs⟩ := by
  have h := search_eq u xs good [] ⟨[],0,3*(encodeKey u).length,2*((encodeKey u).length+1)⟩
  simpa only [install,TableTape.place,stageQuery_eq,List.append_nil] using h

/-- Reuse the established normalization and insertion code. Observe
the deposited key at the typed port, then pass the renewed slot tape
to the search through the accumulated representatives. -/
def acceptRow (b : ℕ) (y : List Bool × Read) (a : Tally (List Bool)) (p : ℕ) : Loop :=
  let u := observe b y.2
  let k := (Tags.normalized u.value).value
  let z := install y.1 k.value a.value
  ⟨z.slots,recordCost u.value (u.reads+1) k.gates a z.table,p+y.2.cost+z.cost⟩

theorem acceptRow_eq (u : Program.State b) (hu : Good (labelOf u)) (s : List Bool)
    (a : Tally (List Bool)) (p : ℕ) (xs : Rows (Program.State b) R)
    (good : Sound xs) (table : a.value = TableTape.pack (xs.map Prod.fst)) :
    acceptRow b (invoke (marks b) (encodeKey u ++ s)) a p =
      ⟨marks b,popRow u a,p+payment u+probeSum payment (labelOf u) xs⟩ := by
  have h := TableTape.fetch_key u []
  rw [List.append_nil] at h
  simp only [acceptRow,invoke_key u hu,observe,h,Tags.normalized_eq,popRow,TableTape.accept,
    render_spec,table,install_eq (labelOf u) xs good]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.install_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.acceptRow_eq
