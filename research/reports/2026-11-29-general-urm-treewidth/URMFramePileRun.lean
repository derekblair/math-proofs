import URMFramePilePath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain
open Forest Forest.TableTape KeyBits KeyBits.Canon URMChoice Linker.Producer
variable {b k : ℕ} {R : Type} [CommRing R]

/-- Preserve the physical suffix, including its contents. A row
pushed last is inserted first. Allow any continuation under it. -/
theorem through_rows (xs : Rows (Program.State b) R) (good : Sound (mapKeys labelOf xs))
    (s f : List Bool) (size : (pile (xs.map Prod.fst) s).1.length + f.length = k) :
    ∃ g, Walk b k ⟨(pile (xs.map Prod.fst) s).1,f⟩ (startRows b)
      ⟨s,g⟩ (afterRows xs) ∧ s.reverse ++ g = (pile (xs.map Prod.fst) s).1.reverse ++ f := by
  induction xs generalizing s with
  | nil => exact ⟨f,.stay _ _ size,rfl⟩
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    have cons : mapKeys labelOf ((u,x)::xs) = (labelOf u,x)::mapKeys labelOf xs := rfl
    rw [cons] at good
    have hu := good (labelOf u,x) (by simp)
    have rest : Sound (mapKeys labelOf xs) := fun y hy => good y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,pile,emit_spec] at size ⊢
    obtain ⟨g,path,same⟩ := ih rest ((true::encodeKey u) ++ s) size
    have room := congrArg List.length same
    simp only [List.length_append,List.length_reverse] at room
    have len : ((true::encodeKey u) ++ s).length + g.length = k := by
      rw [List.length_append]
      exact room.trans size
    refine ⟨_,.chain path (one_row u x hu xs rest s g len),?_⟩
    rw [List.reverse_append,List.append_assoc] at same
    exact same

/-- Witness input head motion for the same grouped raw run.
Internal buffers and the table search are separate observations. -/
def Drains (b : ℕ) (bits : List Bool) :=
  ∀ f : List Bool, Walk b (bits.length+f.length) ⟨bits,f⟩ (startRows b)
    ⟨[],bits.reverse ++ f⟩ (rawRun b (marks b) (bits,0))

theorem drains_pile (xs : Rows (Program.State b) R) (good : Sound (mapKeys labelOf xs)) :
    Drains b (pile (xs.map Prod.fst) [false]).1 := by
  intro f
  let bits := (pile (xs.map Prod.fst) [false]).1
  have result : rawRun b (marks b) (bits,0) =
      {afterRows xs with table := stopDrain (afterRows xs).table} := by
    simp only [bits,rawRun,drainRows_eq xs good,afterRows,zero_add]
    rw [drainRows] <;> rfl
  obtain ⟨g,path,same⟩ := through_rows xs good [false] f (k := bits.length+f.length) rfl
  have size := congrArg List.length same
  simp only [List.length_append,List.length_reverse] at size
  change false::g = bits.reverse ++ f at same
  change Walk b (bits.length+f.length) ⟨bits,f⟩ (startRows b) ⟨[],bits.reverse ++ f⟩
    (rawRun b (marks b) (bits,0))
  rw [result,← same]
  exact .chain path (.stop g _ (read_bits [false] [] g size))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain.through_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain.drains_pile
