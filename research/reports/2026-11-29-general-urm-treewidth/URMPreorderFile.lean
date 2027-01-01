import URMPreorderDevice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open URMTreewidth
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b d : ℕ}

/-- The turn needs no access to a decoded slot. -/
def tapes (x : Device) : Cursor 0 0 :=
  ⟨none,x.input,x.out,x.saved,x.cost⟩

def deliver (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool) :=
  let x := drive b d n (load r h g)
  let z := place (tapes x)
  (z.1,z.2+x.traffic)

def traffic (b d n : ℕ) := 2*width b d+5*(n*width b d)

theorem deliver_eq (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    deliver r c.nodeCount ⟨treeBits c ++ xs,f⟩ g =
      ((translate c r).bits ++ xs,bill c r+(5*(translate c r).bits.length+1)+
        traffic (b+1) d c.nodeCount) := by
  have same (v : Cursor (b+1) d) (p : ℕ) : place (tapes (encode v p)) = place v := rfl
  simp only [deliver,load_eq,drive_eq,complete,same,place_eq,traffic] <;> rfl

def observe (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool) (i j : ℕ) :=
  let x := drive b d i (load r h g)
  let y := drive b d n (load r h g)
  max (space (tapes x)+cells x.active) (turning (tapes y) j+cells y.active)

theorem observe_eq (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool) (i j : ℕ) :
    observe r n h g i j = sample r n h g i j + width b d := by
  have a (v : Cursor b d) (p : ℕ) : space (tapes (encode v p)) = space v := rfl
  have z (v : Cursor b d) (p : ℕ) : turning (tapes (encode v p)) j = turning v j := rfl
  simp only [observe,active_cells]
  simp only [load_eq,drive_eq,a,z,sample]
  omega

theorem file_peak (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    let z := observe r c.nodeCount ⟨treeBits c ++ xs,f⟩ g
    let cap := limit c r xs f g + width (b+1) d
    (∀ i j, z i j ≤ cap) ∧
      z c.nodeCount (2*(translate c r).bits.length+1) = cap := by
  obtain ⟨le,eq⟩ := sample_peak c r xs f g
  simp only [observe_eq]
  exact ⟨fun i j => Nat.add_le_add_right (le i j) _,congrArg (· + width (b+1) d) eq⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.deliver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.observe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.file_peak
