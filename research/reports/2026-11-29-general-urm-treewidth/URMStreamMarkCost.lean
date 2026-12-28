import URMStreamMarkFields
import URMStreamFrameCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open KeyBits KeyBits.Canon Linker Linker.Template
open TableTape.Tags (scriptCharge)
variable {b w n m : ℕ}

/-- Count only list headers. The payload dimensions and seed flags
are still part of the earlier framing count. -/
def seedHeaders (xs : List (Seed w n m)) := listPrice (fun _ => 0) xs

def headers : Script b w n m → ℕ
  | .leaf us xs => (us.length+1) + seedHeaders xs
  | .one c us xs => headers c + (us.length+1) + listPrice seedHeaders xs
  | .two l r us xs =>
    headers l + headers r + (us.length+1) + listPrice (listPrice seedHeaders) xs

theorem payload_room (xs : List (Payload b)) :
    (xs.map carries).sum + (xs.length+1) ≤ ((series (payloadField b)).write xs).length := by
  rw [add_comm]
  simp only [series,tag_length,List.length_flatMap]
  apply Nat.add_le_add_left
  apply List.sum_le_sum
  intro p _
  simp only [carries,Function.comp_apply,payloadField,tag_length,List.length_ofFn]
  omega

/-- A final failed carry occupies one of the two dimension stops,
so no payload carry is assigned to a list header. The nested action
lists contribute only their own tags, including every empty list. -/
theorem headers_carries (data : Script b w n m) :
    scriptCharge carries data + headers data ≤ (tape data).length := by
  have seed := Marks.header_bound (seedField w n m) (fun _ => 0) (fun _ => Nat.zero_le _)
  have one := Marks.header_bound (series (seedField w n m)) seedHeaders seed
  have two := Marks.header_bound (series (series (seedField w n m))) (listPrice seedHeaders) one
  induction data with
  | leaf us xs =>
    have h := payload_room us
    have g : seedHeaders xs ≤ ((series (seedField w n m)).write xs).length := seed xs
    simp only [scriptCharge,headers,tape,List.length_cons,List.length_append]
    omega
  | one c us xs ih =>
    have h := payload_room us
    have g := one xs
    simp only [scriptCharge,headers,tape,List.length_cons,List.length_append]
    omega
  | two l r us xs il ir =>
    have h := payload_room us
    have g := two xs
    simp only [scriptCharge,headers,tape,List.length_cons,List.length_append]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.payload_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.headers_carries
