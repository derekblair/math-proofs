import URMTableWordProbe
import URMTableProbePrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type}

abbrev WordRun := Output (Tally (List Bool))

/-- Use the carry-controlled reader at each one marker. Only the
additional ripple gates accumulate in the outer cost component. -/
def wordSeek (b : ℕ) : List Bool → List Bool → Tally (List Bool) → WordRun
  | key, [], held => ⟨putBack held (dropQuery key []),0⟩
  | key, false::xs, held => ⟨putBack held (installQuery key xs),0⟩
  | key, true::xs, held =>
    let p := wordProbe b key xs held
    let z := p.value
    if z.hit then ⟨putBack z.held (dropQuery z.key z.rest),p.gates⟩
    else
      let t := wordSeek b z.key z.rest z.held
      ⟨t.value,p.gates+t.gates⟩
termination_by _ xs _ => xs.length
decreasing_by exact wordProbe_shorter b key xs held

def wordPlace (b : ℕ) (key xs : List Bool) :=
  let z := stageQuery key
  wordSeek b z.value xs ⟨[],0,z.traffic,z.control⟩

/-- No condition on the query, the initial scratch or the suffix.
Only the stored records need to satisfy the dimension bounds. -/
theorem wordSeek_eq (u : State b) (xs : Rows (State b) R) (good : Sound xs)
    (tail : List Bool) (a : Tally (List Bool)) :
    wordSeek b (encodeKey u) (pack (xs.map Prod.fst) ++ tail) a =
      ⟨seek b (encodeKey u) (pack (xs.map Prod.fst) ++ tail) a,probeSum widthGates u xs⟩ := by
  induction xs generalizing a with
  | nil => simp only [List.map_nil,pack,List.cons_append,wordSeek,seek,probeSum]
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    have hv : Good v := good (v,x) (by simp)
    have rest : Sound xs := fun y hy => good y (List.mem_cons_of_mem _ hy)
    have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
    simp only [List.map_cons,pack,List.cons_append,List.append_assoc]
    rw [wordSeek,seek,wordProbe_key _ v hv,probeRecord_key]
    by_cases hit : u = v
    · simp only [probeSpec,cmp,equalKey_iff,probeSum,if_pos hit,add_zero]
    · simp only [probeSpec,cmp,equalKey_iff,probeSum,if_neg hit,ih (good := rest)]

theorem wordPlace_eq (u : State b) (xs : Rows (State b) R) (good : Sound xs) :
    wordPlace b (encodeKey u) (pack (xs.map Prod.fst)) =
      ⟨place b (encodeKey u) (pack (xs.map Prod.fst)),probeSum widthGates u xs⟩ := by
  have eq := wordSeek_eq u xs good [] ⟨[],0,3*(encodeKey u).length,2*((encodeKey u).length+1)⟩
  simpa only [wordPlace,place,stageQuery_eq,List.append_nil] using eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordSeek_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordPlace_eq
