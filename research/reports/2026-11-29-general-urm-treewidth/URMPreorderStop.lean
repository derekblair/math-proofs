import URMPreorderFile

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open Forest.Stream.Returns (Head getBit)

/-- Recognize the successful header cases of step. No inspection
of either endpoint word or the dense suffix is needed. -/
def header : List Bool → Bool
  | false::_::_ | true::true::_ | true::false::_::_ => true
  | _ => false

def available (x : Device) := x.busy && header x.input.live

theorem name_short (d : ℕ) (h : Head) : (name d h).2.live.length ≤ h.live.length := by
  induction d generalizing h with
  | zero => exact le_rfl
  | succ d ih =>
    obtain ⟨l,f⟩ := h
    cases l with
    | nil => exact ih ⟨[],f⟩
    | cons x xs => exact (ih ⟨xs,x::f⟩).trans (Nat.le_succ _)

theorem consume {b d : ℕ} (v : Cursor b d)
    (go : (v.bank.isSome && header v.input.live) = true) :
    (step v).input.live.length < v.input.live.length := by
  obtain ⟨o,⟨l,f⟩,out,s,p⟩ := v
  cases o with
  | none => simp at go
  | some r =>
    match l with
    | [] | [false] | [true] | [true,false] => simp [header] at go
    | false::false::xs =>
      rw [step,resume]
      split <;> simp <;> omega
    | false::true::xs => simp [step] <;> omega
    | true::false::a::xs =>
      have le := name_short d ⟨xs,a::false::true::f⟩
      simp only [step,List.length_cons]
      omega
    | true::true::xs =>
      let h : Head := ⟨xs,true::true::f⟩
      have le := (name_short d (name d h).2).trans (name_short d h)
      unfold h at le
      simp only [step,List.length_cons]
      omega

theorem cycle_lt (b d : ℕ) (x : Device) (go : available x = true) :
    (cycle b d x).input.live.length < x.input.live.length := by
  let o := if x.busy then some (restore b d x.active).1 else none
  have eq : o.isSome = x.busy := by unfold o; cases e : x.busy <;> rfl
  apply consume (⟨o,x.input,x.out,x.saved,x.cost⟩ : Cursor b d)
  change (o.isSome && header x.input.live) = true
  rw [eq]
  exact go

/-- The busy flag is cleared by a leaf with no saved bank.
A truncated header also stops dispatch. Input length is used
only to justify termination, never as a source of fuel. -/
def drain (b d : ℕ) (x : Device) : Device :=
  if go : available x = true then drain b d (cycle b d x) else x
termination_by x.input.live.length
decreasing_by exact cycle_lt b d x go

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.name_short
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.consume
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.cycle_lt
