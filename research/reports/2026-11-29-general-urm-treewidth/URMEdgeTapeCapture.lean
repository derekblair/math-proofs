import URMEdgeTapeEvents

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
open URMTreewidth
open Forest.Stream.Returns (Head putBit)
open KeyBits (tag)
variable {b k : ℕ}

structure Record where
  device : Device
  codes : List Bool
  tally : Head
  gates : ℕ
  writes : ℕ

/-- Start with a stop. Each dispatch writes one mark above
it, including the final leaf. Neither output controls the loop. -/
def record (b k : ℕ) (x : Device) (s : List Bool) (h : Head) (a p : ℕ) : Record :=
  if go : available x = true then
    let z := packet k x.input
    let y := send z.value s
    record b k (cycle b (k+1) x) y.1 (putBit true h) (a+z.gates) (p+y.2+2)
  else ⟨x,s,h,a,p⟩
termination_by x.input.live.length
decreasing_by exact cycle_lt b (k+1) x go

theorem record_visits (n : ℕ) (v : Cursor b (k+1)) (w : ℕ)
    (s : List Bool) (i a p : ℕ) (ok : Visits n v) :
    record b k (encode v w) s ⟨tag i [],[]⟩ a p =
      record b k (drive b (k+1) n (encode v w)) ((events n v).value.reverse ++ s)
        ⟨tag (i+n) [],[]⟩ (a+(events n v).gates) (p+2*(events n v).value.length+2*n) := by
  induction n generalizing v w s i a p with
  | zero => simp [events,drive]
  | succ n ih =>
    rw [Visits] at ok
    have go : available (encode v w) = true := ok.1
    rw [record b k (encode v w) s _ a p,dif_pos go]
    have input : (encode v w).input = v.input := rfl
    simp only [drive,cycle_eq,input,send_eq,events,merge,List.reverse_append,List.append_assoc,
      List.length_append]
    let z := packet k v.input
    have nextStep := ih (step v) (w+5*width b (k+1)) (z.value.reverse ++ s) (i+1)
      (a+z.gates) (p+2*z.value.length+2) ok.2
    refine nextStep.trans ?_
    rw [show i+1+n = i+(n+1) by omega]
    dsimp only [z]
    congr 1 <;> omega

def capture (r : Bank b (k+1)) (x : Head) (g : List Bool) :=
  record b k (load r x g) [] (putBit false (Motion.fresh [])) 0 2

theorem capture_eq (c : NiceTD (Bus (k+1))) (r : Bank (b+1) (k+1)) (xs f g : List Bool) :
    let h : Head := ⟨treeBits c ++ xs,f⟩
    let z := batch (Dense.endpoints c)
    capture r h g = ⟨drain (b+1) (k+1) (load r h g),z.value.reverse,
      ⟨tag c.nodeCount [],[]⟩,z.gates,2*z.value.length+2*(c.nodeCount+1)⟩ := by
  intro h z
  let v := beginAt r h g
  have ok : Visits c.nodeCount v := visits_prefix c r xs f [] [] g 0
  have out : events c.nodeCount v = z := events_prefix c r xs f [] [] g 0
  have halt : run c.nodeCount v = finishAt c r xs f g := complete c r xs f g
  have tr := record_visits c.nodeCount v (2*width (b+1) (k+1)) [] 0 0 2 ok
  rw [out,List.append_nil,zero_add,zero_add,drive_eq,halt,
    record (b+1) k (encode (finishAt c r xs f g) _),
    dif_neg (by simp [available,encode,finishAt]),
    show 2+2*z.value.length+2*c.nodeCount = 2*z.value.length+2*(c.nodeCount+1) by omega] at tr
  unfold capture h
  rw [drain_eq,load_eq,drive_eq,complete]
  exact tr

theorem tally_path (n : ℕ) :
    Motion.Path (Motion.fresh []) (2*(n+1)) ⟨tag n [],[]⟩ := by
  induction n with
  | zero => exact .write false _
  | succ n ih =>
    rw [show 2*(n+1+1) = 2*(n+1)+2 by omega]
    exact .chain ih (.write true _)

theorem capture_paths (c : NiceTD (Bus (k+1))) (r : Bank (b+1) (k+1)) (xs f g : List Bool) :
    let z := capture r ⟨treeBits c ++ xs,f⟩ g
    ∃ i j, Motion.Path (Motion.fresh []) i (Motion.fresh z.codes) ∧
      Motion.Path (Motion.fresh []) j z.tally ∧ z.writes = i+j := by
  have path := Motion.sending (batch (Dense.endpoints c)).value []
  rw [send_eq,List.append_nil] at path
  simp only [capture_eq]
  exact ⟨_,_,path,tally_path _,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.record_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.capture_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.tally_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.capture_paths
