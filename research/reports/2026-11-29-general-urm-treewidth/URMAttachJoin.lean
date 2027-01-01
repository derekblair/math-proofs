import URMAttachScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Selector
variable {b w h n m : ℕ}

/-- The scan returns the stack for the next left operand. There
is no access to the original right table inside this loop. -/
def outer : List (Operand w h n m) → List (List (List (Seed w n m))) →
    List Bool → Cursor b → Pass b
  | x::xs, g::gs, s, a =>
    let y := readPort x
    let d := scan y.value g s [] a
    let r := outer xs gs d.bits d.cursor
    ⟨r.cursor,r.bits,2+2*y.reads+d.cost+r.cost⟩
  | _, _, s, a => ⟨a,s,2⟩

def outerCost (ys : Entries w h n m) : List (Operand w h n m) →
    List (List (List (Seed w n m))) → ℕ
  | _::xs, g::gs => 2+2*argWidth w h n m+passCost ys g+outerCost ys xs gs
  | _, _ => 2

theorem outer_eq (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) (a : Cursor b) :
    outer xs gs (ribbon ys) a =
      ⟨pump (binary (unpack xs) ys gs) a,ribbon ys,outerCost ys xs gs⟩ := by
  induction xs generalizing gs a with
  | nil => cases gs <;> rfl
  | cons x xs ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      have split : binary (unpack (x::xs)) ys (g::gs) =
          (unary ys g).map (Linker.Task.times x) ++ binary (unpack xs) ys gs := rfl
      simp only [outer,readPort_eq,scan_eq,List.reverse_nil,List.nil_append,List.length_nil,
        mul_zero,zero_add,ih,outerCost,split,pump_append]

def paired (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) (a : Cursor b) :=
  let z := stage ys
  let r := outer xs gs z.1 a
  (r.cursor,z.2+r.cost)

def pairCost (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) :=
  stageCost ys + outerCost ys xs gs

theorem paired_eq (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) (a : Cursor b) :
    paired xs ys gs a = (pump (binary (unpack xs) ys gs) a,pairCost xs ys gs) := by
  simp only [paired,stage_eq,outer_eq,pairCost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.outer_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.paired_eq
