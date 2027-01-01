import URMPreorderSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open URMTreewidth
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells turn_eq)
open Sequential.Serial.Ribbon.Spindle.ForkStep (size after turn_max)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (entry transfer transfer_eq
  turn_path turn_room exit idle)
variable {b d : ℕ}

def beginAt (r : Bank b d) (h : Head) (g : List Bool) : Cursor b d :=
  ⟨some r,h,[],⟨[],g⟩,0⟩

def finishAt (c : NiceTD (Bus d)) (r : Bank b d) (xs f g : List Bool) : Cursor b d :=
  ⟨none,⟨xs,(treeBits c).reverse ++ f⟩,(translate c r).bits.reverse,
    ⟨[],stale c r g⟩,bill c r⟩

theorem complete (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    run c.nodeCount (beginAt r ⟨treeBits c ++ xs,f⟩ g) = finishAt c r xs f g := by
  rw [beginAt,run_prefix]
  simp only [resume,if_pos rfl,List.append_nil,zero_add,finishAt]

/-- Reuse the consumed input cells directly. The unopened suffix
never changes heads. Include even the final blank test. -/
def place (v : Cursor b d) : List Bool × ℕ :=
  let z := transfer ⟨v.out,[]⟩ v.input
  (z.dst.live,v.cost+z.work)

theorem place_eq (c : NiceTD (Bus d)) (r : Bank b d) (xs f g : List Bool) :
    place (finishAt c r xs f g) =
      ((translate c r).bits ++ xs,bill c r+(5*(translate c r).bits.length+1)) := by
  let v := finishAt c r xs f g
  obtain ⟨_,out,work,_,_⟩ := turn_eq ⟨v.out,[]⟩ v.input
  change place v = _
  simp only [place,transfer_eq,out,work]
  simp only [v,finishAt,List.reverse_reverse,List.length_reverse]

def turning (v : Cursor b d) (i : ℕ) :=
  size (after .copy i (entry ⟨v.out,[]⟩ v.input)) + cells v.saved

def capacity (v : Cursor b d) :=
  v.out.length + max (cells v.input) (v.input.live.length+v.out.length) + cells v.saved

theorem turn_peak (v : Cursor b d) :
    (∀ i, turning v i ≤ capacity v) ∧
      turning v (2*v.out.length+1) = capacity v := by
  constructor
  · intro i
    have h := (turn_room ⟨v.out,[]⟩ v.input i).2.2.2
    exact Nat.add_le_add_right h _
  · have e := (turn_path ⟨v.out,[]⟩ v.input).end_eq
    have h := (turn_eq ⟨v.out,[]⟩ v.input).2.2.2.1
    have z : cells idle = 0 := rfl
    unfold turning
    rw [e]
    simp only [size,exit,z,h,turn_max,capacity,zero_add,add_zero]
    simp only [cells,List.length_nil,add_zero]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.complete
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.place_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.turn_peak
