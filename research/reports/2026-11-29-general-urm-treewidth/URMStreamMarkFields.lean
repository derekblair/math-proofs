import URMStreamMarks
import URMStreamFrameRows

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks
open KeyBits.Canon Linker Linker.Template Sequential TableTape
variable {α : Type} {b w n m : ℕ}

/-- A seed is a fixed record with two control flags and no header. -/
def action (w n m : ℕ) (s : List Bool) : Tally (Readout (Seed w n m)) :=
  let a := (seedReader w n m).get s
  ⟨a.out,0,0,a.tests⟩

theorem action_eq (x : Seed w n m) :
    Exact (seedField w n m) (action w n m) (fun _ => 0) (fun _ => 2) (fun _ => 0) x := by
  intro tail
  simp only [action,seed_tests,Reader.agrees,Codec.correct] <;> rfl

/-- Iterate at each of the three nesting depths of a join. A list
of empty lists has one stop per child in addition to the outer tag. -/
theorem nest (p : Codec α) (item : Field α) (c h : α → ℕ)
    (ok : ∀ x, Exact p item (fun _ => 0) c h x) (xs : List α) :
    Exact (series p) (batch item) (fun _ => 0) (listPrice c) (listPrice h) xs := by
  intro tail
  simpa only [zero_sum] using
    batch_eq p item (fun _ => 0) c h xs (fun x _ => ok x) tail

def payloadReader (b : ℕ) (s : List Bool) : Tally (Readout (Payload b)) :=
  let a := Raw.fetch b s
  ⟨a.value,a.gates,0,tagChecks a.value.value+a.tests⟩

theorem payload_eq (p : Payload b) (hu : p.privateCount ≤ 3*b) (hv : p.edgeCount ≤ 3*b) :
    Exact (payloadField b) (payloadReader b) Frames.gates
      (fun x => tagChecks x+Frames.carries x) (fun _ => 0) p := by
  intro tail
  simp only [payloadReader,Frames.fetch_payload p hu hv] <;> rfl

theorem payload_price (xs : List (Payload b)) :
    listPrice (fun x => tagChecks x+Frames.carries x) xs =
      rawPrice xs+(xs.map Frames.carries).sum := by
  have split : (xs.map (fun x => tagChecks x+Frames.carries x)).sum =
      (xs.map tagChecks).sum+(xs.map Frames.carries).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      omega
  have price : rawPrice xs = xs.length+1+(xs.map tagChecks).sum := rfl
  simp only [price,listPrice,split,add_assoc]

theorem payloads_eq (xs : List (Payload b)) (ok : Frames.bounded xs) (tail : List Bool) :
    batch (payloadReader b) ((series (payloadField b)).write xs ++ tail) =
      ⟨⟨xs,tail,((series (payloadField b)).write xs).length⟩,
        (xs.map Frames.gates).sum,2*(xs.length+1),
        rawPrice xs+(xs.map Frames.carries).sum+(xs.length+1)⟩ := by
  have h := batch_eq (payloadField b) (payloadReader b) Frames.gates
    (fun x => tagChecks x+Frames.carries x) (fun _ => 0) xs
    (fun p hp => payload_eq p (ok p hp).1 (ok p hp).2) tail
  rw [payload_price] at h
  simpa only [listPrice,zero_sum,add_zero] using h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.action_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.nest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.payload_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.payload_price
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.payloads_eq
