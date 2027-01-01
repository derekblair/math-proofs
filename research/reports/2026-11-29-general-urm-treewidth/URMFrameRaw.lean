import URMFrameInsert

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits KeyBits.Canon URMChoice Linker.Producer
variable {b : ℕ} {R : Type} [CommRing R]

def drainRows (b : ℕ) : List Bool → Loop → Loop
  | [], a => a
  | false::_, a => { a with table := stopDrain a.table }
  | true::xs, a =>
    let y := invoke a.slots xs
    drainRows b y.2.rest (acceptRow b y a.table a.cost)
termination_by xs _ => xs.length
decreasing_by exact invoke_shorter a.slots xs

def rawCost (us : List (Program.State b)) := (us.map payment).sum

/-- At each pop the table is exactly the collection of the
already popped suffix. Both calls return the slot tape. -/
theorem drainRows_eq (xs : Rows (Program.State b) R) (good : Sound (mapKeys labelOf xs))
    (s : List Bool) :
    let us := xs.map Prod.fst
    drainRows b (pile us s).1 ⟨marks b,⟨[false],0,2,0⟩,0⟩ =
      drainRows b s ⟨marks b,us.foldr popRow ⟨[false],0,2,0⟩,
        rawCost us+collectionSum payment (mapKeys labelOf xs)⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    have cons : mapKeys labelOf ((u,x)::xs) = (labelOf u,x)::mapKeys labelOf xs := rfl
    rw [cons] at good
    have hu := good (labelOf u,x) (by simp)
    have rest : Sound (mapKeys labelOf xs) := fun y hy => good y (List.mem_cons_of_mem _ hy)
    have table := gathered_rows xs
    simp only [gatherTape,drain_pile,drain_stop,stopDrain] at table
    have step := acceptRow_eq u hu s ((xs.map Prod.fst).foldr popRow ⟨[false],0,2,0⟩)
      (rawCost (xs.map Prod.fst)+
      collectionSum payment (mapKeys labelOf xs)) _ (sound_collect rest) table
    simp only [List.map_cons,pile,emit_spec,List.cons_append,ih rest,cons,
      List.foldr_cons,collectionSum]
    rw [drainRows]
    simp only [step]
    simp only [invoke_key u hu,rawCost,List.map_cons,List.sum_cons]
    <;> congr 2 <;> omega

def rawRun (b : ℕ) (bs : List Bool) (w : List Bool × ℕ) : Loop :=
  let z := drainRows b w.1 ⟨bs,⟨[false],0,2,0⟩,0⟩
  let a := z.table
  ⟨z.slots,⟨a.value,a.gates,w.2+a.traffic,a.control⟩,z.cost⟩

theorem rawRun_eq (xs : Rows (Program.State b) R) (good : Sound (mapKeys labelOf xs)) :
    let us := xs.map Prod.fst
    rawRun b (marks b) (pile us [false]) =
      ⟨marks b,gatherTape us,rawCost us+collectionSum payment (mapKeys labelOf xs)⟩ := by
  simp only [rawRun,drainRows_eq xs good,gatherTape,drain_pile,drain_stop]
  rw [drainRows] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.drainRows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.rawRun_eq
