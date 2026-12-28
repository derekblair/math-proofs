import URMEmitStageRoom

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open Sequential.Serial.Ribbon
open KeyBits

/-- During compatibility testing the five active heads pass into
the circuit machine. All four abandoned reader heads per child,
the exhausted save head and the restored source remain in the count. -/
def retained (t x : Head) :=
  let a := (getField t x blank).1
  let c := (nextField a).1
  let z := Spindle.turn c.saved c.source
  cells a.timer+cells a.held+cells c.timer+cells c.held+cells z.src+cells z.dst

theorem retained_bound (b : ℕ) (x : Head) : retained (timer b) x ≤ cells x+8*b := by
  let a := (getField (timer b) x blank).1
  let c := (nextField a).1
  let z := Spindle.turn c.saved c.source
  have before : parked a+Spindle.footprint c ≤ cells x+9*b := field_both b x
  have le : c.saved.live.length ≤ 2*b := saved_size (b := b) (timer b) x rfl
  obtain ⟨_,_,_,src,dst⟩ := Spindle.turn_eq c.saved c.source
  have one : cells a.ordered = b := by
    have h := (getField_spec (b := b) (timer b) x blank rfl).2.1
    unfold a
    rw [h]
    simp [cells]
  have two : cells c.ordered = b := by
    have h := (second_field (b := b) (timer b) x rfl).2.1
    unfold c a
    rw [h]
    simp [cells]
  have clock : cells c.renewed = b := by
    have h := (second_field (b := b) (timer b) x rfl).1
    unfold c a
    rw [h]
    simp [cells,marks]
  unfold parked Spindle.footprint at before
  change cells z.src = cells c.saved at src
  change cells z.dst ≤ cells c.source+c.saved.live.length at dst
  change cells a.timer+cells a.held+cells c.timer+cells c.held+cells z.src+cells z.dst ≤ _
  omega

theorem staged_room (b n k m j : ℕ) (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j))
    (i : ℕ) :
    let t := timer b
    let l := payload x
    let r := payload y
    retained t l + retained (stage t l).timer r +
      Emit.space (after i (prepare t l r).machine) ≤ rowWidth b n m+rowWidth b k j+33*b := by
  intro t l r
  have state := (prepare_spec b n k m j x y).1
  have time : (stage t l).timer = t := (row_spec b n m x).1
  have left := retained_bound b l
  have right := retained_bound b r
  have leftSize : cells l = rowWidth b n m := by simp [l,payload,cells]
  have rightSize : cells r = rowWidth b k j := by simp [r,payload,cells]
  rw [leftSize] at left
  rw [rightSize] at right
  rw [time]
  have peak : Emit.space (after i (prepare t l r).machine) ≤ 17*b := by
    unfold t l r
    rw [state]
    exact room _ _ i
  unfold t at peak ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.retained_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.staged_room
