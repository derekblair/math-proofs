import URMStorageChoice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor)
open Memory.Frame (marks)
open Forest.Stream.Returns (Head putBit)

structure Retired where
  out : Head
  idle : Head
  work : ℕ

/-- Test the latch. A register hit routes its word directly to the
output and drains the superseded cell through the final stop. -/
def retireRegister (base : Head) : Option (List Bool) → Retired
  | none => ⟨base,⟨[],[]⟩,1⟩
  | some row =>
    let z := Spindle.drain base
    ⟨⟨row,[]⟩,z.1,1+z.2⟩

theorem retireRegister_spec (base : Head) (hit : Option (List Bool)) :
    let z := retireRegister base hit
    z.out.live = resolve base.live id hit ∧ z.idle.live = [] ∧
      z.work ≤ 3*base.live.length+2 := by
  cases hit with
  | none =>
    refine ⟨rfl,rfl,?_⟩
    simp only [retireRegister]
    omega
  | some row =>
    obtain ⟨done,fee,_⟩ := Spindle.drain_eq base
    refine ⟨rfl,done,?_⟩
    simp only [retireRegister,fee]
    omega

/-- One latch test, one XOR and one push in either branch. The
base head supplies the tail unchanged. Only the required bit of
a socket is used, so drain every remaining bit on that head. -/
def retireBypass (base : Head) : Option (List Bool) → Retired
  | none =>
    let a := Spindle.popZero base
    ⟨putBit (Bool.xor a.bit true) a.head,⟨[],[]⟩,1+a.work+3⟩
  | some row =>
    let a := Spindle.popZero base
    let b := Spindle.popZero ⟨row,[]⟩
    let z := Spindle.drain b.head
    ⟨putBit (Bool.xor b.bit true) a.head,z.1,1+a.work+3+b.work+z.2⟩

theorem retireBypass_spec (base : Head) (hit : Option (List Bool)) :
    let z := retireBypass base hit
    z.out.live = invert (resolve base.live (applySkip base.live) hit) ∧ z.idle.live = [] := by
  obtain ⟨xs,f⟩ := base
  cases hit with
  | none => cases xs <;> exact ⟨rfl,rfl⟩
  | some row =>
    refine ⟨?_,(Spindle.drain_eq (Spindle.popZero ⟨row,[]⟩).head).1⟩
    cases xs <;> cases row <;> rfl

theorem retireBypass_le (base : Head) (bs : List Bool) (d : ℕ) (h : Cursor) (hd : 0 < d) :
    (retireBypass base (gather bs (marks d) h none 0).hit).work ≤ 3*d+8 := by
  have a := (Spindle.popZero_spec base).2.2.1
  cases e : (gather bs (marks d) h none 0).hit with
  | none =>
    simp only [retireBypass]
    omega
  | some row =>
    have len := hit_width bs d h 0 row e
    obtain ⟨_,tail,fee,_⟩ := Spindle.popZero_spec ⟨row,[]⟩
    have p := (Spindle.drain_eq (Spindle.popZero ⟨row,[]⟩).head).2.1
    simp only [retireBypass,p,tail,List.length_tail,len]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.retireRegister_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.retireBypass_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.retireBypass_le
