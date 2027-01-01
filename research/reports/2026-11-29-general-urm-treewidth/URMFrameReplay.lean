import URMFrameTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
theorem distance_append (s t : List Access) :
    distance (s ++ t) = distance s + distance t := by
  induction s with
  | nil => simp [distance]
  | cons a s ih => simp only [List.cons_append,distance,ih,add_assoc]

theorem code_append (s t : List Access) :
    encodeOps (s ++ t) = encodeOps s ++ encodeOps t := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.cons_append,encodeOps,ih,List.append_assoc]

def track (w : Bool) (i : ℕ) (xs : List Bool) := encodeOps (burst w i xs)

theorem track_step (w : Bool) (i : ℕ) (x : Bool) (xs : List Bool) :
    track w i (x::xs) =
      List.replicate i true ++ false::w::(w && x)::track w (i+1) xs := by
  simp only [track,burst,encodeOps]

theorem track_length (w : Bool) (i : ℕ) (xs : List Bool) :
    (track w i xs).length = ramp i xs.length + 3*xs.length := by
  obtain ⟨a,b⟩ := burst_size w i xs
  rw [track,encoded_length,a,b]

theorem replay_tracks (xs : List Bool) :
    run (List.replicate xs.length false) (track true 0 xs ++ track false 0 xs) =
      ⟨xs,[],List.replicate xs.length false ++ xs,30*ramp 0 xs.length+66*xs.length+2⟩ := by
  obtain ⟨a,b⟩ := burst_size true 0 xs
  obtain ⟨c,d⟩ := burst_size false 0 xs
  have t := run_eq (schedule_trace xs)
  simp only [schedule,code_append,distance_append,List.length_append,
    List.length_replicate,a,b,c,d] at t
  unfold track
  rw [t]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.distance_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.code_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.track_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.track_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.replay_tracks
