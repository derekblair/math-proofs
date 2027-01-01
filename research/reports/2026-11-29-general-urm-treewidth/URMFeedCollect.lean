import URMFeedRestore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head)
open Sequential.HeadTape (Cursor contents draw draw_spec)
open Sequential.Serial.Ribbon hiding inspect
open KeyBits
open Routing hiding route

structure Loaded where
  word : Head
  restored : Head
  work : ℕ

/-- The tag stack becomes the save head for the payload. Turn
both parts back together. Only actual input bits are restored. -/
def collect (t s h : Head) :=
  let a := getField t s h
  let z := Spindle.ForkStep.Turn.transfer a.1.saved a.1.source
  Loaded.mk a.1.ordered z.dst (a.2+z.work)

theorem collect_eq {w : ℕ} (x : Bus w) (pre xs f : List Bool) :
    let h : Head := ⟨pre.reverse,[]⟩
    let s : Head := ⟨List.ofFn x ++ xs,pre.reverse ++ f⟩
    let r := collect (timer w) s h
    r.word = ⟨List.ofFn x,[]⟩ ∧ r.restored = ⟨pre ++ (List.ofFn x ++ xs),f⟩ ∧
      r.work ≤ 22*w+5*pre.length+3 := by
  intro h s r
  let p : Cursor := ⟨h.live,s.live⟩
  let a := getField (timer w) s h
  obtain ⟨_,bits,atEnd,cost⟩ := getField_spec (b := w) (timer w) s h rfl
  change a.1.ordered = ⟨List.ofFn (draw w p).1,[]⟩ at bits
  change Spindle.cursor a.1 = (draw w p).2 at atEnd
  change a.2 ≤ 17*w+2 at cost
  have word : (draw w p).1 = x := by
    rw [(draw_spec w p).1]
    change (Sequential.pull w (List.ofFn x ++ xs)).value = x
    rw [Sequential.pull_spec]
  have live : a.1.saved.live.reverse ++ a.1.source.live = pre ++ (List.ofFn x ++ xs) := by
    change contents (Spindle.cursor a.1) = _
    rw [atEnd,(draw_spec w p).2.2.1]
    simp only [contents,p,h,s,List.reverse_reverse]
  have same : a.1.source.free = a.1.saved.live ++ f :=
    aligned_field (timer w) s h f rfl
  have back : (Spindle.turn a.1.saved a.1.source).dst =
      ⟨pre ++ (List.ofFn x ++ xs),f⟩ := by
    have z := Spindle.turn_back a.1.saved.live a.1.saved.free a.1.source.live f
    rw [live,← same] at z
    exact z
  have size : a.1.saved.live.length ≤ pre.length+w := by
    change (Spindle.cursor a.1).saved.length ≤ _
    rw [atEnd]
    simpa only [p,h,List.length_reverse] using (draw_spec w p).2.2.2
  have fee := (Spindle.turn_eq a.1.saved a.1.source).2.2.1
  rw [word] at bits
  unfold r collect
  simp only [Spindle.ForkStep.Turn.transfer_eq]
  exact ⟨bits,back,show a.2+(Spindle.turn a.1.saved a.1.source).work ≤ _ by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.collect_eq
