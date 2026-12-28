import URMAttachStage

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Selector
open Sequential (record fetch_record)
variable {b w h n m : ℕ}

structure Pass (b : ℕ) where
  cursor : Cursor b
  bits : List Bool
  cost : ℕ

def rewind (a : Cursor b) (s held : List Bool) : Pass b :=
  let z := TableTape.shiftBits held s 0
  ⟨a,z.1,3+5*z.2⟩

/-- Match right operands with groups until either stream ends.
The marker and word are saved on scratch. Only the consumed
prefix is rewound, including when there are too few groups. -/
def scan (x : Operand w h n m) : List (List (Seed w n m)) →
    List Bool → List Bool → Cursor b → Pass b
  | g::gs, bit::s, held, a =>
    let y := Sequential.fetch (argLayout w h n m) s
    let z := TableTape.shiftBits (record (argLayout w h n m) y.value) (bit::held) 0
    let d := seeds (fun j => Linker.Task.times x (.times y.value j)) g a
    let r := scan x gs y.rest z.1 d.1
    ⟨r.cursor,r.bits,6+2*y.reads+2*z.2+d.2+r.cost⟩
  | _, s, held, a => rewind a s held

def passCost : Entries w h n m → List (List (Seed w n m)) → ℕ
  | _::ys, g::gs => 11+9*argWidth w h n m+seedCost g+passCost ys gs
  | _, _ => 3

theorem scan_eq (x : Operand w h n m) (ys : Entries w h n m)
    (gs : List (List (Seed w n m))) (held : List Bool) (a : Cursor b) :
    scan x gs (ribbon ys) held a =
      ⟨pump ((unary ys gs).map (Linker.Task.times x)) a,
        held.reverse ++ ribbon ys,5*held.length+passCost ys gs⟩ := by
  induction ys generalizing gs held a with
  | nil =>
    cases gs <;> change rewind a [] held = ⟨a,held.reverse ++ [],5*held.length+3⟩ <;>
      simp only [rewind,TableTape.shiftBits_eq,zero_add,add_comm]
  | cons y ys ih =>
    cases gs with
    | nil =>
      change rewind a (ribbon (y::ys)) held =
        ⟨a,held.reverse ++ ribbon (y::ys),5*held.length+3⟩
      simp only [rewind,TableTape.shiftBits_eq,zero_add,add_comm]
    | cons g gs =>
      have split : unary (y::ys) (g::gs) =
          (g.map (startTask h)).map (Linker.Task.times y.2) ++ unary ys gs := rfl
      simp only [ribbon,scan,fetch_record,TableTape.shiftBits_eq,seeds_eq,ih,
        split,List.map_append,List.map_map,Function.comp_def,pump_append,passCost,
        List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
        List.cons_append,List.nil_append,List.length_append,List.length_reverse,
        List.length_cons,IndexTape.word_length]
      congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.scan_eq
