import URMHandoffInvariant

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Linker.Producer
variable {b w h n m k : ℕ}

theorem root_form (buf : Buffer w h n m) (v : MachineBits w h n m) (ok : Intact v) :
    Form (root buf v).1 := by
  obtain ⟨state,f⟩ := v
  cases state with
  | done => exact ok
  | _ => exact ⟨[],rfl⟩

/-- The physical stack, including its stop, equals the complete
encoding of the ordered table, for every input suffix. -/
theorem root_bits (o : Outline b k) (N : ℕ) (le : nodes (description n m o) ≤ N)
    (buf : Buffer ((k+1)+(k+1)) h n m) (tail : List Bool) :
    let s := (Spool.generate n m o tail).out
    let v := (sample b (2*N) (boot buf s)).1.1.1
    (root buf v).1.bits = IndexTape.tape (assemble (description n m o) buf).value.rows [] := by
  intro s v
  have ok : Intact v := sample_intact b (2*N) (boot buf s) True.intro
  have state : project v = (Attach.sample b (2*N) (Returns.boot buf s [] [] ⟨[],[]⟩,[])).1.1.1 :=
    congrArg (fun r : Attach.Reading ((k+1)+(k+1)) h n m => r.1.1.1) (generated o (2*N) tail buf)
  have out := congrArg Prod.fst (root_eq buf v s)
  change display (root buf v).1 = (IndexTape.result s buf (project v)).1.value.value at out
  rw [state] at out
  change display (root buf v).1 = (Attach.execute b N s buf).1.1.1.value.value at out
  have bits : s = Template.tape (description n m o) ++ tail := by
    simpa only [wordProduce_eq,write_eq] using (Spool.generate_spec n m o tail).1
  rw [Attach.execute_eq,bits,
    (IndexTape.execute_tape (description n m o) (Frames.description_fits n m o) N le tail buf).1] at out
  rw [form_exact _ (root_form buf v ok),out]

theorem root_length (o : Outline b k) (N : ℕ) (le : nodes (description n m o) ≤ N)
    (buf : Buffer ((k+1)+(k+1)) h n m) (tail : List Bool) :
    let s := (Spool.generate n m o tail).out
    let v := (sample b (2*N) (boot buf s)).1.1.1
    (root buf v).1.bits.length ≤ JobTape.treeWork (description n m o) buf + 1 := by
  simp only [root_bits o N le buf tail,IndexTape.tape_length,List.length_nil,add_zero]
  exact Nat.add_le_add_right (IndexTape.assembled_extent _ _) 1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.root_form
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.root_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.root_length
