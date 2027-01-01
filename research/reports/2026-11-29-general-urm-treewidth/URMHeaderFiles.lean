import URMHeaderClocks
import URMPreorderInterior

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open KeyBits (tag tag_length)
open Returns (Head)
open CodeGen.Roster
open Linker.Allocation
open Preorder.Motion (Tracks Inside all_steps boundary inside_le)

def source (t q : ℕ) (xs f h u : List Bool) :=
  let x := (start (pack t q xs f) h u).1
  (Slots.splitInput x.val).1.source

theorem source_eq (t q : ℕ) (xs f h u : List Bool) :
    source t q xs f h u = ⟨xs,(tag t []).reverse ++ spent t q xs f h u⟩ := by
  simp only [source,start_eq,prefixed,Slots.split_eq,Slots.ready]

def other (t q : ℕ) (h u : List Bool) := 3*(t+1) + kept q h u

/-- The input changes roles again. Preorder takes the very same
head as the split. Its four-head observation now includes the old
input and the initially free saved frames. Only the split outputs
and count tapes need to be added. -/
def files (t N q : ℕ) (xs f h u g : List Bool) (i j : ℕ) :=
  let r := Linker.Allocation.blank (t+1) (Nat.log 2 q+1)
  Preorder.observe r N (source t q xs f h u) g i j + other t q h u

theorem base_le (t N q : ℕ) (xs f h u g : List Bool) :
    reserved t q xs f h u g ≤ files t N q xs f h u g N 0 := by
  let d := Nat.log 2 q+1
  let r := Linker.Allocation.blank (t+1) d
  let x := source t q xs f h u
  let z := Preorder.drive (t+1) d N (Preorder.load r x g)
  have prior := ((Preorder.Motion.initial r x g).chain
    (all_steps (t+1) d N (Preorder.load r x g))).bound.1
  have le : Preorder.Motion.size z ≤ Preorder.observe r N x g N 0 := le_max_left _ _
  have e : Spindle.cells x = Spindle.cells (pack t q xs f).val := by
    simp only [x,source_eq,Spindle.cells,pack,tag_length,List.length_append,List.length_reverse,
      List.length_nil,spent_length]
    omega
  have m : Spindle.cells x + g.length ≤ Preorder.observe r N x g N 0 := by
    have bound := prior.trans le
    simpa only [Preorder.Motion.size,Preorder.Motion.empty,Preorder.space,Preorder.tapes,
      Spindle.cells,List.length_nil,add_zero,zero_add] using bound
  change _ ≤ Preorder.observe r N x g N 0 + other t q h u
  unfold reserved other
  omega

def Routed (t N q : ℕ) (xs f h u g : List Bool) : Prop :=
    let d := Nat.log 2 q+1
    let r := Linker.Allocation.blank (t+1) d
    let x := source t q xs f h u
    let y := Preorder.load r x g
    Tracks (Preorder.Motion.empty x g) (Preorder.drive (t+1) d N y) ∧
      (∀ i, i ≤ N → ∃ p, Inside r N x g (Preorder.drive (t+1) d i y) p) ∧
      ∀ v p, Inside r N x g v p →
        Preorder.Motion.size v + other t q h u ≤ files t N q xs f h u g N 0 ∧
          p ≤ (Preorder.deliver r N x g).2

theorem inside (t N q : ℕ) (xs f h u g : List Bool) :
    Routed t N q xs f h u g := by
  unfold Routed
  intro d r x y
  refine ⟨(Preorder.Motion.initial r x g).chain (all_steps (t+1) d N y),boundary r N x g,?_⟩
  intro v p cut
  obtain ⟨room,paid⟩ := inside_le r N x g cut
  refine ⟨Nat.add_le_add_right (room.trans (le_max_left _ _)) _,paid.trans ?_⟩
  simp only [Preorder.Motion.cost,Preorder.deliver,Preorder.place,Preorder.tapes]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.source_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.base_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.inside
