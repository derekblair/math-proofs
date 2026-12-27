import URMCodeGates

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (pull pull_spec emit emit_spec)
variable {h b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A temporary record holds one child payload or the concatenated
pair. Its fixed width is supplied by the dimensions of the group. -/
structure Loaded (h : ℕ) where
  word : Bus h
  rest : List Bool
  writes : ℕ
  reads : ℕ

def loadChild (x : Bus h) (tail : List Bool) : Loaded h :=
  let w := emit tail (List.ofFn x)
  let r := pull h w.1
  ⟨r.value,r.rest,w.2,r.reads⟩

theorem loadChild_eq (x : Bus h) (tail : List Bool) :
    loadChild x tail = ⟨x,tail,h,h⟩ := by
  simp only [loadChild,emit_spec,pull_spec,List.length_ofFn]

def addTraffic {α : Type} (n : ℕ) (t : Tally α) : Tally α :=
  ⟨t.value,t.gates,n+t.traffic,t.control⟩

def useChild (x : Bus h) (run : Bus h → Tally (List Bool)) :=
  let r := loadChild x []
  addTraffic (r.writes+r.reads) (run r.word)

theorem useChild_eq (x : Bus h) (run : Bus h → Tally (List Bool)) :
    useChild x run = addTraffic (h+h) (run x) := by
  rw [useChild,loadChild_eq]

variable (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))
    (gate : (Fin (b+q) → Bus d) → Output Bool)


/-- Everything up to the compact stream uses only the activity wires
and the test circuit. No admitted set or enumeration is an input. -/
def filterBits (fit : Fintype.card (Pins a E) < 2^d) : Tally (List Bool) :=
  let w := rawStream a f fit
  let z := screen gate w.bits
  ⟨z.bits,w.gates+z.gates,w.writes+z.reads+z.writes,w.control+z.control⟩

/-- Only the proof of validity uses the specification of the test. -/
def consume (fit : Fintype.card (Pins a E) < 2^d)
    (u : Tally (List Bool)) (ok : AdmittedTape a f A d u.value) : Tally (List ↥A) :=
  let r := readPassing a f A fit u.value ok
  ⟨r.codes,u.gates,u.traffic+r.reads,u.control+r.control⟩

variable (spec : ∀ c, (gate (fields a f d c)).value = true ↔ c ∈ A)
    (fit : Fintype.card (Pins a E) < 2^d)

include spec in
theorem source_ok (extra : ℕ) (u : Tally (List Bool))
    (eq : u = addTraffic extra (filterBits a f gate fit)) :
    AdmittedTape a f A d u.value := by
  subst u
  exact screened_ok a f A gate spec fit

/-- Feed the final reader from the measured stream. The child record
contributes only its actual writes and reads to the previous sweep. -/
theorem consume_eq (extra : ℕ) (u : Tally (List Bool))
    (eq : u = addTraffic extra (filterBits a f gate fit))
    (ok : AdmittedTape a f A d u.value) :
    consume a f A fit u ok = addTraffic extra (sweep a f A gate spec fit) := by
  subst u
  simp only [consume,filterBits,addTraffic,sweep,Nat.add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.loadChild_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.useChild_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.source_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.consume_eq
