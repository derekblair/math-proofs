import URMTableWordSearch
import URMTableTotals
import URMTableTagFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type}

def wordAccept (p : Payload b) (reads : ℕ) (a : WordRun) : WordRun :=
  let k := (Tags.normalized p).value
  let z := wordPlace b k.value a.value.value
  ⟨recordCost p reads k.gates a.value z.value,a.gates+z.gates⟩

def wordStop (a : WordRun) : WordRun := ⟨stopDrain a.value,a.gates⟩

/-- The only input besides the capacity is the output of a stack
writer on the initial stop. The outer meter starts at zero. -/
def wordStack (b : ℕ) (w : List Bool × ℕ) : WordRun :=
  let z := drainWith b wordAccept wordStop w.1 ⟨⟨[false],0,2,0⟩,0⟩
  let a := z.value
  ⟨⟨a.value,a.gates,w.2+a.traffic,a.control⟩,z.gates⟩

theorem wordAccept_eq (u : State b) (reads : ℕ) (a : Tally (List Bool)) (g : ℕ)
    (xs : Rows (State b) R) (good : Sound xs) (table : a.value = pack (xs.map Prod.fst)) :
    wordAccept (payload u) reads ⟨a,g⟩ =
      ⟨accept (payload u) reads a,g+probeSum widthGates (labelOf u) xs⟩ := by
  simp only [wordAccept,Tags.normalized_eq,accept,render_spec,table,wordPlace_eq (labelOf u) xs good]

variable [CommRing R]

theorem wordFold_eq (xs : Rows (State b) R) (good : Sound (mapKeys labelOf xs)) :
    (xs.map Prod.fst).foldr (fun u => wordAccept (payload u) ((encodeKey u).length+1))
      ⟨⟨[false],0,2,0⟩,0⟩ =
        ⟨(xs.map Prod.fst).foldr popRow ⟨[false],0,2,0⟩,
          collectionSum widthGates (mapKeys labelOf xs)⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    have cons : mapKeys labelOf ((u,x)::xs) = (labelOf u,x)::mapKeys labelOf xs := rfl
    rw [cons] at good
    have rest : Sound (mapKeys labelOf xs) := fun y hy => good y (List.mem_cons_of_mem _ hy)
    have table := gathered_rows xs
    simp only [gatherTape,drain_pile,drain_stop,stopDrain] at table
    simp only [List.map_cons,List.foldr_cons,ih rest,cons,collectionSum]
    exact wordAccept_eq u _ _ _ _ (sound_collect rest) table

/-- Equality includes the representative order, render and comparison
gates, all transfers and all tests. Count the extra gates only on
the prefixes actually searched, including hits. -/
theorem wordStack_eq (xs : Rows (State b) R) (good : Sound (mapKeys labelOf xs)) :
    wordStack b (pile (xs.map Prod.fst) [false]) =
      ⟨gatherTape (xs.map Prod.fst),collectionSum widthGates (mapKeys labelOf xs)⟩ := by
  simp only [wordStack,gatherTape,drainWith_pile,drain_pile,drain_stop,wordFold_eq xs good]
  rw [drainWith] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordAccept_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFold_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordStack_eq
