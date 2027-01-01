import URMStreamBlock
import URMTableChildCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open TableTape
variable {b : ℕ} {xs : List (State b)}

/-- The equality is erased. The supplied bits, including those returned
by the preceding call, are the only source for the next scan. -/
abbrev Source (xs : List (State b)) := {s : Store b // s = packed xs}

theorem source_eq (s : Source xs) : s.val.val = TableTape.pack xs ++ [] := by
  rw [s.property,List.append_nil] <;> rfl

theorem source_valid (s : Source xs) (good : ∀ x ∈ xs, Good x) : Child.Valid b s.val.val :=
  ⟨xs,[],source_eq s,good⟩

theorem restored (s : Source xs) (good : ∀ x ∈ xs, Good x) {α : Type}
    (step : State b → α → α) (a : α) :
    (Child.scan step a s.val.val (source_valid s good)).value.value.2 = (packed xs).val := by
  rw [Child.scan_eq step a xs [] s.val.val (source_valid s good) (source_eq s) good]
  exact congrArg Subtype.val s.property

def keepSource (ys : List Bool) (h : ys = (packed xs).val) : Source xs :=
  ⟨⟨ys,h.symm ▸ (packed xs).property⟩,Subtype.ext h⟩

/-- Use the two-pass reader for a batch. Return the restored store,
with the arithmetic separated from the reference group tally. -/
def wordKeep (s : Source xs) (good : ∀ x ∈ xs, Good x) (f : State b → Tally (Batch b)) :
    Raw.Meter (Tally (Batch b)) × Source xs :=
  let step := fun u => group (f u)
  let r := Child.scan step (start b) s.val.val (source_valid s good)
  (⟨extra r.value.traffic r.value.control r.value.value.1,r.gates,r.tests⟩,
    keepSource r.value.value.2 (restored s good step (start b)))

theorem wordKeep_eq (s : Source xs) (good : ∀ x ∈ xs, Good x) (f : State b → Tally (Batch b)) :
    wordKeep s good f =
      (⟨scanGroups s.val f,Child.twice Raw.gates xs,Child.twice Raw.carries xs⟩,s) := by
  apply Prod.ext
  · have word := Child.scan_eq (fun u => group (f u)) (start b) xs [] s.val.val
      (source_valid s good) (source_eq s) good
    have ref := rewind_eq (fun u => group (f u)) (start b) xs [] s.val.val
      s.val.property (source_eq s)
    simp only [wordKeep,scanGroups,keepGroups,word,ref]
  · exact Subtype.ext ((wordKeep s good f).2.property.trans s.property.symm)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.source_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.source_valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.restored
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordKeep_eq
