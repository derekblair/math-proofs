import URMSpindleBatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Restore the source at its left edge, and turn the accumulated
word stack onto the output head. Return all heads to the caller. -/
def settle (v : Pack) (dst : Head) : Pack × Head :=
  let r := turn v.field.saved v.field.source
  let t := turn v.stack dst
  let u := {v.field with saved := r.src,source := r.dst}
  (⟨u,t.src,v.work+r.work+t.work⟩,t.dst)

theorem settle_spec {v : Pack} {d : ℕ} {h : Cursor} {xs : List Bool}
    (ok : linked v d h xs) (dst : Head) :
    let z := settle v dst
    linked z.1 d ⟨[],home h⟩ [] ∧ z.2.live = xs.reverse ++ dst.live ∧
      z.1.work = v.work+(5*h.saved.length+1)+(5*xs.length+1) ∧
      size z.1+cells z.2 ≤ size v+cells dst+h.saved.length+xs.length := by
  obtain ⟨ready,t,pos,stk⟩ := ok
  obtain ⟨a,b,c,e,f⟩ := turn_eq v.field.saved v.field.source
  obtain ⟨g,i,j,k,l⟩ := turn_eq v.stack dst
  rw [stk] at i j l
  subst h
  have homePos : (turn v.field.saved v.field.source).dst.live = home (cursor v.field) := by
    rw [home_eq]
    exact b
  refine ⟨⟨ready,t,?_,g⟩,i,?_,?_⟩
  · simp only [settle,cursor,a,homePos]
  · simp only [settle,cursor,c,j]
  · simp only [settle,cursor,size,footprint,e,k]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.settle_spec
