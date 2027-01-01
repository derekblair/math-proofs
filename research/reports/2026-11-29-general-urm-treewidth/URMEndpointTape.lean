import URMEndpointEvents

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
open URMTreewidth
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

structure Log where
  device : Device
  tape : List Bool
  work : ℕ

/-- Add an initially empty output tape to the dispatch loop.
Append each register bit at the head before the next dispatch.
The meter here counts only the extra pushes. -/
def capture (b d : ℕ) (x : Device) (s : List Bool) (p : ℕ) : Log :=
  if go : available x = true then
    let z := send (packet d x.input) s
    capture b d (cycle b d x) z.1 (p+z.2)
  else ⟨x,s,p⟩
termination_by x.input.live.length
decreasing_by exact cycle_lt b d x go

theorem capture_visits (n : ℕ) (v : Cursor b d) (w : ℕ)
    (s : List Bool) (p : ℕ) (ok : Visits n v) :
    capture b d (encode v w) s p =
      capture b d (drive b d n (encode v w)) ((events n v).reverse ++ s)
        (p+2*(events n v).length) := by
  induction n generalizing v w s p with
  | zero => simp [events,drive]
  | succ n ih =>
    rw [Visits] at ok
    have go : available (encode v w) = true := ok.1
    rw [capture b d (encode v w) s p,dif_pos go]
    simp only [drive,cycle_eq,send_eq,events,List.reverse_append,List.append_assoc,
      List.length_append]
    have stepEq := ih (step v) (w+5*width b d)
      ((packet d v.input).reverse ++ s) (p+2*(packet d v.input).length) ok.2
    rw [show p+2*((packet d v.input).length+(events n (step v)).length) =
      p+2*(packet d v.input).length+2*(events n (step v)).length by omega]
    exact stepEq

theorem capture_eq (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    let x := load r ⟨treeBits c ++ xs,f⟩ g
    let data := stream (Dense.endpoints c)
    capture (b+1) d x [] 0 = ⟨drain (b+1) d x,data.reverse,2*data.length⟩ := by
  intro x data
  let v := beginAt r ⟨treeBits c ++ xs,f⟩ g
  have ok : Visits c.nodeCount v := visits_prefix c r xs f [] [] g 0
  have bitsEq : events c.nodeCount v = data := events_prefix c r xs f [] [] g 0
  have halt : run c.nodeCount v = finishAt c r xs f g := complete c r xs f g
  have tr := capture_visits c.nodeCount v (2*width (b+1) d) [] 0 ok
  rw [bitsEq,List.append_nil,zero_add,drive_eq,halt,capture (b+1) d (encode (finishAt c r xs f g) _),
    dif_neg (by simp [available,encode,finishAt])] at tr
  unfold x
  rw [drain_eq,load_eq,drive_eq,complete]
  exact tr

theorem write_path (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    let x := load r ⟨treeBits c ++ xs,f⟩ g
    let z := capture (b+1) d x [] 0
    Motion.Path (Motion.fresh []) z.work (Motion.fresh z.tape) := by
  have h := Motion.sending (stream (Dense.endpoints c)) []
  rw [send_eq,List.append_nil] at h
  simp only [capture_eq]
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.capture_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.capture_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.write_path
