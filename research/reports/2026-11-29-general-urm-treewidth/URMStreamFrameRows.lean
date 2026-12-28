import URMStreamPrice
import URMTableRawStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open KeyBits KeyBits.Canon Linker.Template Sequential TableTape
variable {b : ℕ}

def bounded (xs : List (Payload b)) :=
  ∀ p ∈ xs, p.privateCount ≤ 3*b ∧ p.edgeCount ≤ 3*b

def carries (p : Payload b) := rowWidth b p.privateCount p.edgeCount + 1

def gates (p : Payload b) :=
  5*Forest.depth b*(p.privateCount+p.edgeCount) +
    5*probeWidth b*(p.edgeCount+rowWidth b p.privateCount p.edgeCount+1)

/-- The list length replaces stack markers. Each row still uses the two
dimension words and the fixed-field countdown, including its last test. -/
def rows (b : ℕ) : ℕ → List Bool → Raw.Meter (Readout (List (Payload b)))
  | 0, s => ⟨⟨[],s,0⟩,0,0⟩
  | j+1, s =>
    let a := Raw.fetch b s
    let r := rows b j a.value.rest
    ⟨⟨a.value.value::r.value.value,r.value.rest,a.value.reads+r.value.reads⟩,
      a.gates+r.gates,tagChecks a.value.value+a.tests+r.tests⟩

theorem fetch_payload (p : Payload b) (hu : p.privateCount ≤ 3*b)
    (hv : p.edgeCount ≤ 3*b) (tail : List Bool) :
    Raw.fetch b ((payloadField b).write p ++ tail) =
      ⟨⟨p,tail,((payloadField b).write p).length⟩,gates p,carries p⟩ := by
  obtain ⟨u,v,x⟩ := p
  simp only [payloadField,tag_length,List.length_ofFn,gates,carries]
  exact Raw.fetch_eq hu hv x tail

theorem rows_eq (xs : List (Payload b)) (ok : bounded xs) (tail : List Bool) :
    rows b xs.length (xs.flatMap (payloadField b).write ++ tail) =
      ⟨⟨xs,tail,(xs.flatMap (payloadField b).write).length⟩,
        (xs.map gates).sum,(xs.map tagChecks).sum+(xs.map carries).sum⟩ := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have head := ok p (by simp)
    have rest : bounded ps := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,rows,
      fetch_payload p head.1 head.2,ih rest,List.length_append,List.map_cons,List.sum_cons]
      <;> congr 1 <;> omega

def group (b : ℕ) (s : List Bool) :=
  let a := readTag s
  let z := rows b a.value a.rest
  (⟨⟨z.value.value,z.value.rest,a.reads+z.value.reads⟩,
    z.gates,a.reads+z.tests⟩ : Raw.Meter (Readout (List (Payload b))))

theorem group_eq (xs : List (Payload b)) (ok : bounded xs) (tail : List Bool) :
    group b ((series (payloadField b)).write xs ++ tail) =
      ⟨⟨xs,tail,((series (payloadField b)).write xs).length⟩,
        (xs.map gates).sum,rawPrice xs+(xs.map carries).sum⟩ := by
  have price : rawPrice xs = xs.length+1+(xs.map tagChecks).sum := rfl
  simp only [group,series,read_tag,rows_eq xs ok,tag_length,price,add_assoc]

/-- One tag delimiter pays for the last carry, including when the
fixed part is empty. The other delimiter and list header are spare. -/
theorem group_carries (xs : List (Payload b)) :
    (xs.map carries).sum ≤ ((series (payloadField b)).write xs).length := by
  simp only [series,tag_length,List.length_flatMap]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply List.sum_le_sum
  intro p _
  simp only [carries,Function.comp_apply,payloadField,tag_length,List.length_ofFn]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.fetch_payload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.rows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.group_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.group_carries
