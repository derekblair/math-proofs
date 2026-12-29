import URMTagDrive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- Count stale cells as well as live bits. Initial extent is the
entire input head. Only a push to a blank cell increases it. -/
def Pause (w : Head) (es : List Event) (n : ℕ) : Prop :=
  ∃ a b, es = a ++ b ∧ n = cells w + gain a

theorem pauses (w : Head) (es : List Event) :
    Attains (Pause w es) (cells w + gain es) ∧
    ∀ a b, es = a ++ b → work a ≤ work es := by
  refine ⟨⟨⟨es,[],(List.append_nil es).symm,rfl⟩,?_⟩,?_⟩
  · rintro n ⟨a,b,rfl,rfl⟩
    rw [(append_cost a b).2]
    omega
  · rintro a b rfl
    rw [(append_cost a b).1]
    omega

/-- A single execution from the restored word, with the actual
output of the tag supplier as the comparison target. The event
list is an external observation and is never a control input. -/
def Checked (d q : ℕ) (w : Head) : Prop :=
  let y := generate d w
  let z := supply d w
  let es := y.2.2
  let peak := cells w + 5*d + count q*(d+d)
  y.1 = z.1 ∧ y.2.1.pc = .done ∧ y.2.1.tags = Motion.fresh z.2.1 ∧
    (∃ a, Steps d (load d w).2.1 (count q+2*q+1) y.2.1 a ∧ es = (load d w).2.2 ++ a) ∧
    Event.short ∉ es ∧ work es = totalWork d q ∧
    work es + savedWork d q = z.2.2 ∧
    cells y.1 + size y.2.1 = peak ∧ Attains (Pause w es) peak ∧
    (∀ a b, es = a ++ b → work a ≤ totalWork d q) ∧
    ∀ i u a, Steps d (load d w).2.1 i u a →
      let past := (load d w).2.2 ++ a
      ∃ j b, Steps d u j y.2.1 b ∧ i+j = count q+2*q+1 ∧ es = past ++ b ∧
        work past ≤ totalWork d q ∧ cells w + gain past ≤ peak

theorem checked {d : ℕ} (pos : 0 < d) (q : ℕ) (fit : q < 2^d) (w : Head)
    (eq : w.live = List.ofFn (digits d q)) : Checked d q w := by
  obtain ⟨hw,⟨stop,tags,extent⟩,⟨cost,space,safe⟩,path⟩ := generate_eq q fit w eq
  obtain ⟨_,_,_,same,_,len,fee,_,_⟩ := loaded q fit w eq
  obtain ⟨peak,bound⟩ := pauses w (generate d w).2.2
  rw [space,← add_assoc] at peak
  unfold Checked
  dsimp only
  refine ⟨hw,stop,tags,path,safe,cost,?_,?_,peak,?_,?_⟩
  · rw [cost,fee]
    unfold savedWork
    simpa only [add_assoc] using saving d q pos
  · rw [hw,same,extent,len,add_assoc]
  · intro a b h
    exact (bound a b h).trans cost.le
  · intro i u a part
    obtain ⟨es,run,events⟩ := path
    obtain ⟨j,b,rest,len,p⟩ := part.suffix run stop
    have split : (generate d w).2.2 = ((load d w).2.2 ++ a) ++ b := by
      rw [events,p,List.append_assoc]
    exact ⟨j,b,rest,len,split,(bound _ _ split).trans cost.le,peak.2 _ ⟨_,_,split,rfl⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.pauses
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.checked
