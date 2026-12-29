import URMPreorderInterior
import URMDirectFrontSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
open URMTreewidth Dense Linker CodeGen.Roster
open Linker.Allocation.Preorder.Motion (Inside)

def checked (t N q : ℕ) (xs f g : List Bool) : Prop :=
  let v := Source.generate t q xs f
  let h := (Slots.splitInput v.1.val).1.source
  let d := Nat.log 2 q+1
  let r := Allocation.blank (t+1) d
  let y := Allocation.Preorder.load r h g
  let z := Allocation.Preorder.drive (t+1) d N y
  Allocation.Preorder.Motion.Tracks (Allocation.Preorder.Motion.empty h g) z ∧
    (∀ i, i ≤ N → ∃ p, Inside r N h g (Allocation.Preorder.drive (t+1) d i y) p) ∧
    (∀ u p, Inside r N h g u p →
      Allocation.Preorder.Motion.size u + Allocation.Preorder.registers (t+1) d ≤
        Front.sample t N q xs f g ⟨0,0,0,0,0,N,0,0⟩ ∧
      p ≤ (Allocation.Preorder.deliver r N h g).2)

open Linker.Allocation.Preorder.Motion (all_steps boundary inside_le)

theorem checked_input (t N q : ℕ) (xs f g : List Bool) : checked t N q xs f g := by
  let v := Source.generate t q xs f
  let h := (Slots.splitInput v.1.val).1.source
  let d := Nat.log 2 q+1
  let r := Allocation.blank (t+1) d
  let y := Allocation.Preorder.load r h g
  let z := Allocation.Preorder.drive (t+1) d N y
  refine ⟨(Allocation.Preorder.Motion.initial r h g).chain (all_steps (t+1) d N y),boundary r N h g,?_⟩
  intro u p hu
  obtain ⟨a,b⟩ := inside_le r N h g hu
  constructor
  · have le : Allocation.Preorder.Motion.size z ≤
        Allocation.Preorder.observe r N h g N 0 := le_max_left _ _
    refine (Nat.add_le_add_right (a.trans le) _).trans ?_
    unfold Front.sample
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · refine b.trans ?_
    simp only [Allocation.Preorder.Motion.cost,Allocation.Preorder.deliver,
      Allocation.Preorder.place,Allocation.Preorder.tapes]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front.checked_input
