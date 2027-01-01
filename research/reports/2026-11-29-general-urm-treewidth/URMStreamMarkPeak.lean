import URMStreamMarkSpace
import URMStreamMarkCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
open KeyBits.Canon Linker Linker.Template
variable {α : Type} {b w n m : ℕ}

theorem flat_peak (xs : List α) : peak (fun _ => 0) xs = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [peak,ih,List.length_cons]
    omega

/-- A bounded payload needs no header scratch while its bits are
being read. The whole raw list reaches its maximum before popping. -/
theorem payload_space (xs : List (Payload b)) (ok : Frames.bounded xs) :
    Footprint (series (payloadField b)) (payloads b) (fun us => us.length+1) xs := by
  have body (x : Payload b) (hx : x ∈ xs) :
      Footprint (payloadField b) (direct (payloadReader b) (fun _ => rfl)) (fun _ => 0) x := by
    intro l r tail
    simp only [direct,payloadReader,Frames.fetch_payload x (ok x hx).1 (ok x hx).2]
    exact ⟨rfl,by omega⟩
  have h := nested_space (payloadField b) (direct (payloadReader b) (fun _ => rfl))
    (fun _ => 0) xs body
  have eq : peak (fun _ : Payload b => 0) = (fun us => us.length+1) := funext flat_peak
  rw [eq] at h
  exact h

theorem seed_space (xs : List (Seed w n m)) :
    Footprint (series (seedField w n m)) (actions w n m) Frames.seedHeaders xs := by
  have body (x : Seed w n m) :
      Footprint (seedField w n m) (direct (action w n m) (fun _ => rfl)) (fun _ => 0) x := by
    intro l r tail
    simp only [direct,action,Reader.agrees,Codec.correct]
    exact ⟨rfl,by omega⟩
  have h := nested_space (seedField w n m) (direct (action w n m) (fun _ => rfl))
    (fun _ => 0) xs (fun x _ => body x)
  have eq : peak (fun _ : Seed w n m => 0) = Frames.seedHeaders := by
    funext ys
    simp only [flat_peak,Frames.seedHeaders,listPrice,zero_sum,add_zero]
  rw [eq] at h
  exact h

theorem unary_space (xs : List (List (Seed w n m))) :
    Footprint (series (series (seedField w n m))) (nested (actions w n m))
      (peak Frames.seedHeaders) xs :=
  nested_space (series (seedField w n m)) (actions w n m) Frames.seedHeaders xs
    (fun x _ => seed_space x)

/-- At a join the parent marks are still live during an inner
group. Take the maximum with the incoming scratch length, so the
same cells can be reused across successive top-level fields. -/
theorem join_space (xs : List (List (List (Seed w n m)))) :
    Footprint (series (series (series (seedField w n m)))) (nested (nested (actions w n m)))
      (peak (peak Frames.seedHeaders)) xs ∧
    peak (peak Frames.seedHeaders) xs ≤ listPrice (listPrice Frames.seedHeaders) xs := by
  refine ⟨nested_space (series (series (seedField w n m))) (nested (actions w n m))
    (peak Frames.seedHeaders) xs (fun x _ => unary_space x),?_⟩
  exact (peak_bounds (peak Frames.seedHeaders) (listPrice Frames.seedHeaders) xs (fun ys =>
    (peak_bounds Frames.seedHeaders Frames.seedHeaders ys (fun _ => le_rfl)).2)).2

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.flat_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.payload_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.seed_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.unary_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.join_space
