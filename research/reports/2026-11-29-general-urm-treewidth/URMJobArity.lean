import URMJobPairs
import URMStreamFrameCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open Returns Linker KeyBits KeyBits.Canon
variable {b w h n m : ℕ}

def Within (d : ℕ) (js : List (Linker.Task w h n m)) := ∀ j ∈ js, words j ≤ d

theorem literal_bound (h : ℕ) (xs : List (Seed w n m)) :
    Within 1 (xs.map (startTask h)) := by
  intro j hj
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
  cases x <;> exact le_rfl

theorem attach_bound (d : ℕ) (xs : Entries w h n m) (gs : List (List (Linker.Task w h n m)))
    (ok : ∀ g ∈ gs, Within d g) :
    Within (d+1) (Linker.attach xs gs) := by
  induction xs generalizing gs with
  | nil =>
    intro j hj
    simp [Linker.attach] at hj
  | cons x xs ih =>
    cases gs with
    | nil =>
      intro j hj
      simp [Linker.attach] at hj
    | cons g gs =>
      intro j hj
      change j ∈ g.map (Linker.Task.times x.2) ++ Linker.attach xs gs at hj
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact Nat.succ_le_succ (ok g (by simp) t ht)
      · exact ih gs (fun u hu => ok u (List.mem_cons_of_mem _ hu)) j h

theorem one_bound (xs : Entries w h n m) (gs : List (List (Seed w n m))) :
    Within 2 (unary xs gs) := by
  unfold unary
  apply attach_bound 1
  intro g hg
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
  exact literal_bound h x

theorem two_bound (xs ys : Entries w h n m) (gs : List (List (List (Seed w n m)))) :
    Within 3 (binary xs ys gs) := by
  unfold binary
  apply attach_bound 2
  intro g hg
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
  exact one_bound ys x

def pairLimit (b w h n m : ℕ) := 73 + 11*keyWidth b + 12*argWidth w h n m

theorem pair_le (u : Payload b) (j : Linker.Task w h n m)
    (hu : u.privateCount ≤ 3*b ∧ u.edgeCount ≤ 3*b) (hj : words j ≤ 3) :
    pairWork u j ≤ pairLimit b w h n m := by
  have cap : (render u).value.length ≤ keyWidth b := by
    simp only [render,writeKey,tag_length,List.length_ofFn]
    exact frame_length hu.1 hu.2
  have prod := Nat.mul_le_mul_right (unit w h n m) hj
  unfold pairWork pairLimit
  unfold unit at prod ⊢
  omega

theorem work_le {d : ℕ} (hd : d ≤ 3) (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (ok : Frames.bounded us) (bound : Within d js) :
    work us js ≤ us.length * pairLimit b w h n m := by
  induction us generalizing js with
  | nil => cases js <;> simp [work]
  | cons u us ih =>
    cases js with
    | nil => exact Nat.zero_le _
    | cons j js =>
      have head := pair_le u j (ok u (by simp)) ((bound j (by simp)).trans hd)
      have tail := ih js (fun v hv => ok v (List.mem_cons_of_mem _ hv))
        (fun i hi => bound i (List.mem_cons_of_mem _ hi))
      rw [work,List.length_cons,Nat.succ_mul,add_comm (us.length * _)]
      exact Nat.add_le_add head tail

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.literal_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.attach_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.one_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.two_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.pair_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.work_le
