import URMInsideRoute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks)
open KeyBits
variable {b : ℕ}

/-- Feed.inspect's actual input to its last loop. The masks and
timer here are the heads returned by routing. -/
def inspectStart (w x y : Head) : Emit.Frame :=
  let a := route (clock w).made x
  let c := route a.timer y
  ⟨.build,c.timer,blank,a.active,c.active,a.used,c.used,false,false,true,0,0,0⟩

theorem inspectStart_eq (u v : State b) :
    inspectStart (timer b) (marked u [] []) (marked v [] []) =
      entry (rowPins u) (rowPins v) := by
  have bits := (clock_eq (timer b)).2.1
  rw [Roster.timerSize] at bits
  obtain ⟨t,l,a,_,_⟩ := route_spec u [] [] _ bits
  obtain ⟨s,r,c,_,_⟩ := route_spec v [] [] (timer b) rfl
  simp only [inspectStart,t,s,l,r,a,c] <;> rfl

/-- Retain both routes and the width fork throughout the compatibility
writer and interpreter. Its six-head budget is also reserved for the
subsequent loads, so counting a mask or timer twice is harmless. -/
def inspectExtra (w x y : Head) (i j : ℕ) :=
  let t := (clock w).made
  let s := inspectStart w x y
  let circuit := max (Emit.space (Emit.after i s)) (Emit.budget s)
  forkExtra w i + routeExtra t x i + routeExtra (route t x).timer y j + circuit

theorem inspectExtra_le (u v : State b) (i j : ℕ) :
    inspectExtra (timer b) (marked u [] []) (marked v [] []) i j ≤
      headerSize u+headerSize v+36*b := by
  have fork := forkExtra_le (timer b) i
  have bits := (clock_eq (timer b)).2.1
  rw [Roster.timerSize] at bits fork
  have left := markedExtra_le _ bits u i
  have right := markedExtra_le (timer b) rfl v j
  have t := (route_spec u [] [] _ bits).1
  have room := Emit.room (rowPins u) (rowPins v) i
  have cap : Emit.budget (entry (rowPins u) (rowPins v)) ≤ 17*b := by
    simp only [Emit.budget,Emit.space,entry,building,cells,marks,tape,pending,List.length_nil,
      List.length_replicate,List.length_map,indices,List.length_ofFn]
    omega
  simp only [inspectExtra,t,inspectStart_eq]
  omega

/-- The longest good payload already occurs with both counts at
their maxima. Reserve the full marked header at those maxima even
for a short row. This gives the extra slack for inspection. -/
theorem delivered_spare (u : State b) (hu : Good u) (i : ℕ) :
    let a := timer b
    let d := timer (depth b)
    let x := marked u [] []
    max (cells a+cells d+cells x) (delivered a d x i) + headerSize u + 18*b ≤ loadLimit b := by
  intro a d x
  unfold x d a
  let y := (rowField b u.1 u.2.1).bits u.2.2
  have word := (loadRow_eq u hu _ _ (Roster.timerSize b) (Roster.timerSize (depth b)) [] []).1
  have bound := loadCut_le (timer b) (timer (depth b)) u.1 u.2.1 (List.ofFn y ++ []) [] i
  have w := row_span b u.1 u.2.1
  simp only [CodeGen.field_eq hu.2.1 hu.2.2.1] at w
  have n := hu.2.1
  have m := hu.2.2.1
  have edge := Nat.mul_le_mul_right (1+3*depth b) m
  have hi : 3*b ≤ 3*b := le_rfl
  have full := frame_length (b := b) hi hi
  rw [row_span,CodeGen.field_eq (b := b) hi hi] at full
  rw [delivered,word,marked_eq]
  simp only [headerSize,loadLimit,cells,timer,marks,Emit.payload,
    headBits,List.length_replicate,List.length_append,tag_length,List.length_ofFn,List.length_nil,
    y] at bound ⊢
  omega

/-- Use the earlier load cuts without changing their restored inputs.
Keep the original tapes even at an early pause, plus all inspection
scratch, the width digit tape and the verdict. -/
def checkedCells (a : Head) (i j : ℕ) (k l : List Bool) :=
  let d := Roster.dimensions a
  let x := Feeder.stamp k
  let y := Feeder.stamp l
  let base := cells d.slots+cells d.digit+cells x+cells y+1
  max base (pairCells a i j k l) + inspectExtra d.slots x y i j

variable (a : Head) (ha : a.live.length = b)
include ha in
theorem checkedCells_le (i j : ℕ) (u v : State b) (hu : Good u) (hv : Good v) :
    checkedCells a i j (encodeKey u) (encodeKey v) ≤ 2*loadLimit b+1 := by
  obtain ⟨width,left,right⟩ := inspect_exact u v _ (Roster.timerSize b) [] [] [] []
  have x := delivered_spare u hu i
  have y := delivered_spare v hv j
  have z := inspectExtra_le u v i j
  simp only [checkedCells,pairCells,Roster.dimensions_eq a b ha,Feeder.stamp_eq,width,left,right]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.inspectStart_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.inspectExtra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.delivered_spare
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.checkedCells_le
