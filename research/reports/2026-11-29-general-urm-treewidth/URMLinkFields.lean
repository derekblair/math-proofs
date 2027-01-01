import URMLinkTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
open KeyBits KeyBits.Canon Routing Sequential

/-- On encoded inputs the reader consumes exactly one field.
The unread suffix can be any bit list. -/
structure Codec (α : Type) where
  write : α → List Bool
  read : List Bool → Readout α
  correct : ∀ x tail, read (write x ++ tail) = ⟨x,tail,(write x).length⟩

def readTag : List Bool → Readout ℕ
  | [] => ⟨0,[],0⟩
  | false::xs => ⟨0,xs,1⟩
  | true::xs =>
    let a := readTag xs
    ⟨a.value+1,a.rest,a.reads+1⟩

theorem read_tag (j : ℕ) (xs tail : List Bool) :
    readTag (tag j xs ++ tail) = ⟨j,xs ++ tail,j+1⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [tag,List.cons_append,readTag,ih]

def payloadField (b : ℕ) : Codec (Payload b) where
  write x := tag x.privateCount (tag x.edgeCount (List.ofFn x.bits))
  read xs :=
    let a := readTag xs
    let d := readTag a.rest
    let z := Sequential.pull (rowWidth b a.value d.value) d.rest
    ⟨⟨a.value,d.value,z.value⟩,z.rest,a.reads+(d.reads+z.reads)⟩
  correct x tail := by
    simp only [read_tag,pull_spec,tag_length,List.length_ofFn]

def seedWidth (w n m : ℕ) := 2+(w+((n+1)+width m))

def seedLayout (w n m : ℕ) : Layout (Seed w n m) (seedWidth w n m) :=
  ((flagBit.pair flagBit).pair ((raw w).pair ((raw (n+1)).pair (raw (width m))))).via
    (fun x : Seed w n m => match x with
      | .fixed v => ((false,false),zero w,v.objective,v.residue)
      | .skip e v => ((true,false),e,v.objective,v.residue)
      | .take e v => ((true,true),e,v.objective,v.residue))
    (fun z =>
      let v : Wires n m := ⟨z.2.2.1,z.2.2.2⟩
      if z.1.1 then
        if z.1.2 then .take z.2.1 v else .skip z.2.1 v
      else .fixed v)
    (by intro x; cases x <;> rfl)

def seedField (w n m : ℕ) : Codec (Seed w n m) where
  write := record (seedLayout w n m)
  read := Sequential.fetch (seedLayout w n m)
  correct x tail := by
    rw [fetch_record]
    simp only [record,List.length_ofFn]

theorem seed_length {w n m : ℕ} (x : Seed w n m) :
    ((seedField w n m).write x).length = seedWidth w n m := by
  simp only [seedField,record,List.length_ofFn]

variable {α : Type}

def takeFields (p : Codec α) : ℕ → List Bool → Readout (List α)
  | 0, xs => ⟨[],xs,0⟩
  | k+1, xs =>
    let a := p.read xs
    let d := takeFields p k a.rest
    ⟨a.value::d.value,d.rest,a.reads+d.reads⟩

theorem take_fields (p : Codec α) (xs : List α) (tail : List Bool) :
    takeFields p xs.length (xs.flatMap p.write ++ tail) =
      ⟨xs,tail,(xs.flatMap p.write).length⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,takeFields,
      p.correct,ih,List.length_append]

/-- A unary length includes a terminating zero even for an empty group. -/
def series (p : Codec α) : Codec (List α) where
  write xs := tag xs.length (xs.flatMap p.write)
  read xs :=
    let a := readTag xs
    let d := takeFields p a.value a.rest
    ⟨d.value,d.rest,a.reads+d.reads⟩
  correct xs tail := by simp only [read_tag,take_fields,tag_length]

theorem series_bound (p : Codec α) (xs : List α) (r d : ℕ)
    (len : xs.length ≤ r) (each : ∀ x ∈ xs, (p.write x).length ≤ d) :
    ((series p).write xs).length ≤ 1+r*(1+d) := by
  have le : (xs.flatMap p.write).length ≤ xs.length*d := by
    rw [List.length_flatMap]
    calc
      _ ≤ (xs.map fun _ => d).sum := List.sum_le_sum fun x hx => each x hx
      _ = _ := by simp
  simp only [series,tag_length]
  have more := Nat.mul_le_mul_right d len
  rw [mul_add,mul_one]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.read_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.seed_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.take_fields
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.series_bound
