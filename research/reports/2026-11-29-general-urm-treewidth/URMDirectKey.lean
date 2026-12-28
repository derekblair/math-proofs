import URMAlignSpool
import URMAlignRun
import URMSpoolInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits Linker.Template TableTape
variable {b : ℕ}

/-- Only the deposited bits survive erasure. There is no array
of child states at this interface. -/
abbrev Key (b : ℕ) := {k : List Bool // ∃ u : State b, k = encodeKey u ∧ Good u}

def field (k : Key b) := ((payloadField b).read k.val).value

theorem field_eq (k : Key b) (u : State b) (eq : k.val = encodeKey u) :
    field k = KeyBits.Canon.payload u := by
  have h := fetch_key u []
  rw [List.append_nil] at h
  rw [field,eq,h]

theorem has (k : Key b) : HasRow (field k) := by
  obtain ⟨u,eq,_⟩ := k.property
  exact ⟨u,field_eq k u eq⟩

def row (k : Key b) := asState (field k) (has k)

theorem row_eq (k : Key b) (u : State b) (eq : k.val = encodeKey u) :
    row k = u := asState_eq _ _ _ (field_eq k u eq)

theorem ready (k : Key b) : Good (row k) ∧ k.val = encodeKey (row k) := by
  obtain ⟨u,eq,g⟩ := k.property
  rw [row_eq k u eq]
  exact ⟨g,eq⟩

open Sequential.Serial.Memory

/-- Each invocation certifies both the delivered key and the
remaining tape. Carry the slot tape returned by the reader. -/
theorem advance (bs xs : List Bool) (size : bs = Sequential.Serial.Memory.Frame.marks b)
    (ok : Child.Valid b (true::xs)) :
    let y := Frame.invoke bs xs
    (∃ u : State b, y.2.key = encodeKey u ∧ Good u) ∧
      y.1 = Sequential.Serial.Memory.Frame.marks b ∧ Child.Valid b y.2.rest := by
  obtain ⟨us,tail,eq,good⟩ := ok
  cases us with
  | nil => simp [TableTape.pack] at eq
  | cons u us =>
    rw [TableTape.pack,List.cons_append,List.append_assoc] at eq
    have g := good u (by simp)
    rw [size,(List.cons.inj eq).2,Frame.invoke_key u (Child.label_good u g)]
    exact ⟨⟨u,rfl,g⟩,rfl,us,tail,rfl,fun v hv => good v (List.mem_cons_of_mem _ hv)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.field_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.has
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.row_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.advance
