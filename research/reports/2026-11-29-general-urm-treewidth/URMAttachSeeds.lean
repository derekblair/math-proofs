import URMAttachFeed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Selector
variable {b w h n m : ℕ}

/-- The wrapper has zero, one or two fixed operand ports. Each
seed tests two tags and the availability of seed and payload.
Continue consuming the group even when the payload stream ends. -/
def seeds (wrap : Linker.Task w h n m → Linker.Task w h n m) :
    List (Seed w n m) → Cursor b → Cursor b × ℕ
  | [], a => (a,1)
  | x::xs, a =>
    let r := seeds wrap xs (issue (wrap (startTask h x)) a)
    (r.1,4+r.2)

def seedCost (xs : List (Seed w n m)) := 1+4*xs.length

theorem seeds_eq (wrap : Linker.Task w h n m → Linker.Task w h n m)
    (xs : List (Seed w n m)) (a : Cursor b) :
    seeds wrap xs a = (pump ((xs.map (startTask h)).map wrap) a,seedCost xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [seeds,ih,List.map_cons,pump,seedCost,List.length_cons]
    congr 1 <;> omega

/-- The unary child and the restored left child deliver a fixed
word at a time. Count the reads reported by the field reader. -/
def readPort (x : Operand w h n m) :=
  let p := argLayout w h n m
  Sequential.fetch p (Sequential.record p x)

theorem readPort_eq (x : Operand w h n m) :
    readPort x = ⟨x,[],argWidth w h n m⟩ := by
  simpa only [readPort,List.append_nil] using Sequential.fetch_record (argLayout w h n m) x []

/-- The left operand is loaded once even for an empty group.
No child key participates in attachment. -/
def single : Entries w h n m → List (List (Seed w n m)) → Cursor b → Cursor b × ℕ
  | x::xs, g::gs, a =>
    let y := readPort x.2
    let d := seeds (Linker.Task.times y.value) g a
    let r := single xs gs d.1
    (r.1,2+2*y.reads+d.2+r.2)
  | _, _, a => (a,2)

def singleCost : Entries w h n m → List (List (Seed w n m)) → ℕ
  | _::xs, g::gs => 2+2*argWidth w h n m+seedCost g+singleCost xs gs
  | _, _ => 2

theorem single_eq (xs : Entries w h n m) (gs : List (List (Seed w n m))) (a : Cursor b) :
    single xs gs a = (pump (unary xs gs) a,singleCost xs gs) := by
  induction xs generalizing gs a with
  | nil => cases gs <;> rfl
  | cons x xs ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      have split : unary (x::xs) (g::gs) =
          (g.map (startTask h)).map (Linker.Task.times x.2) ++ unary xs gs := rfl
      simp only [single,readPort_eq,seeds_eq,ih,split,pump_append,singleCost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.seeds_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.readPort_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.single_eq
