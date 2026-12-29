import URMLinkReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits KeyBits.Canon Linker Linker.Template Sequential
variable {α : Type}

/-- Count the decisions on framing and flags alongside the original
read counter. The inequality holds even on a truncated string. -/
structure Checked (α : Type) where
  out : Readout α
  tests : ℕ
  small : tests ≤ out.reads

structure Reader (p : Codec α) where
  get : List Bool → Checked α
  agrees : ∀ s, (get s).out = p.read s

def rawReader (b : ℕ) : Reader (payloadField b) where
  get s :=
    let a := readTag s
    let d := readTag a.rest
    let z := Sequential.pull (rowWidth b a.value d.value) d.rest
    ⟨⟨⟨a.value,d.value,z.value⟩,z.rest,a.reads+(d.reads+z.reads)⟩,a.reads+d.reads,
      Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  agrees _ := rfl

theorem pull_reads (d : ℕ) (s : List Bool) : (Sequential.pull d s).reads = d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [Sequential.pull,ih]

/-- Charge both flags for each action, even a fixed literal. -/
def seedReader (w n m : ℕ) : Reader (seedField w n m) where
  get s :=
    let z := (seedField w n m).read s
    ⟨z,2,by
      change 2 ≤ (Sequential.pull (seedWidth w n m) s).reads
      rw [pull_reads,seedWidth]
      exact Nat.le_add_right _ _⟩
  agrees _ := rfl

variable {p : Codec α} (r : Reader p)

def many : ℕ → List Bool → Checked (List α)
  | 0, s => ⟨⟨[],s,0⟩,0,le_rfl⟩
  | k+1, s =>
    let a := r.get s
    let d := many k a.out.rest
    ⟨⟨a.out.value::d.out.value,d.out.rest,a.out.reads+d.out.reads⟩,
      a.tests+d.tests,Nat.add_le_add a.small d.small⟩

theorem many_eq (k : ℕ) (s : List Bool) :
    (many r k s).out = takeFields p k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [many,ih,Reader.agrees,takeFields]

def repeated : Reader (series p) where
  get s :=
    let a := readTag s
    let d := many r a.value a.rest
    ⟨⟨d.out.value,d.out.rest,a.reads+d.out.reads⟩,
      a.reads+d.tests,Nat.add_le_add_left d.small _⟩
  agrees s := by simp only [many_eq,series]

theorem many_tests (price : α → ℕ)
    (ok : ∀ x tail, (r.get (p.write x ++ tail)).tests = price x)
    (xs : List α) (tail : List Bool) :
    (many r xs.length (xs.flatMap p.write ++ tail)).tests = (xs.map price).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,many,ok,
      Reader.agrees,Codec.correct,ih,List.map_cons,List.sum_cons]

/-- The exact control charge includes the terminating zero, even
at every empty inner group of a Cartesian product. -/
theorem repeated_tests (price : α → ℕ)
    (ok : ∀ x tail, (r.get (p.write x ++ tail)).tests = price x)
    (xs : List α) (tail : List Bool) :
    ((repeated r).get ((series p).write xs ++ tail)).tests =
      xs.length+1+(xs.map price).sum := by
  simp only [repeated,series,read_tag,many_tests r price ok]

theorem raw_tests (b : ℕ) (x : Payload b) (tail : List Bool) :
    ((rawReader b).get ((payloadField b).write x ++ tail)).tests =
      (x.privateCount+1)+(x.edgeCount+1) := by
  simp only [rawReader,payloadField,read_tag]

theorem seed_tests (w n m : ℕ) (x : Seed w n m) (tail : List Bool) :
    ((seedReader w n m).get ((seedField w n m).write x ++ tail)).tests = 2 := rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.pull_reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.many_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.many_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.repeated_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.raw_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.seed_tests
