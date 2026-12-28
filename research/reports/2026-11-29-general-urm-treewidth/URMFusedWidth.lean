import URMFusedPayload
import URMStreamMarkCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open KeyBits KeyBits.Canon Linker Linker.Template
variable {α : Type} {b w n m : ℕ}

def subtotal (f : α → ℕ) (xs : List α) := (xs.map f).sum

theorem divide_list (p : Codec α) (markers bits : α → ℕ)
    (split : ∀ x, (p.write x).length = markers x + bits x) (xs : List α) :
    ((series p).write xs).length = listPrice markers xs + subtotal bits xs := by
  induction xs with
  | nil => simp [series,listPrice,subtotal,tag_length]
  | cons x xs ih =>
    simp only [series,listPrice,subtotal,tag_length,List.flatMap_cons,List.length_append,
      List.map_cons,List.sum_cons,List.length_cons,split] at ih ⊢
    omega

def dataBits (p : Payload b) := rowWidth b p.privateCount p.edgeCount
def literalBits (_ : Seed w n m) := seedWidth w n m

theorem payload_width (us : List (Payload b)) :
    ((series (payloadField b)).write us).length =
      us.length+1+(us.map TableTape.tagChecks).sum+subtotal dataBits us := by
  apply divide_list (payloadField b) TableTape.tagChecks dataBits
  intro p
  simp only [payloadField,tag_length,List.length_ofFn,TableTape.tagChecks,dataBits,add_assoc]

theorem seed_width (xs : List (Seed w n m)) :
    ((series (seedField w n m)).write xs).length =
      Frames.seedHeaders xs + subtotal literalBits xs := by
  apply divide_list (seedField w n m) (fun _ => 0) literalBits
  intro x
  simp only [seed_length,zero_add,literalBits]

theorem unary_width (gs : List (List (Seed w n m))) :
    ((series (series (seedField w n m))).write gs).length =
      listPrice Frames.seedHeaders gs + subtotal (subtotal literalBits) gs :=
  divide_list (series (seedField w n m)) Frames.seedHeaders (subtotal literalBits) seed_width gs

theorem join_width (gs : List (List (List (Seed w n m)))) :
    ((series (series (series (seedField w n m)))).write gs).length =
      listPrice (listPrice Frames.seedHeaders) gs +
        subtotal (subtotal (subtotal literalBits)) gs :=
  divide_list (series (series (seedField w n m))) (listPrice Frames.seedHeaders)
    (subtotal (subtotal literalBits)) unary_width gs

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.divide_list
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.payload_width
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.seed_width
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.unary_width
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.join_width
