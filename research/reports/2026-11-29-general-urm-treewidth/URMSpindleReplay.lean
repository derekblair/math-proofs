import URMSpindleSettle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Use the actual returned heads for final rewind and delivery.
Rows and timer are independent tapes. No integer bounds are inputs. -/
def replay (r : Head) (v : Pack) (dst : Head) : Head × Pack × Head :=
  let z := batch r v
  (z.1,settle z.2 dst)

theorem replay_spec (r : Head) {v : Pack} {d : ℕ} {src : List Bool}
    (ok : linked v d ⟨[],src⟩ []) (dst : Head) :
    let z := replay r v dst
    let k := r.live.length
    z.1.live = [] ∧ cells z.1 = cells r ∧
      linked z.2.1 d ⟨[],src⟩ [] ∧
      z.2.2.live = List.ofFn (HeadTape.draw (k*d) ⟨[],src⟩).1 ++ dst.live ∧
      z.2.1.work ≤ v.work+k*(32*d+6)+3 ∧
      size z.2.1+cells z.2.2 ≤ size v+cells dst+7*(k*d) := by
  obtain ⟨empty,rowsSize,active,fee,cap⟩ := batch_spec r ok
  obtain ⟨ready,out,paid,bound⟩ := settle_spec active dst
  obtain ⟨_,_,back,room⟩ := HeadTape.draw_spec (r.live.length*d) ⟨[],src⟩
  rw [home_eq,back] at ready
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.length_ofFn]
    at out paid bound
  simp only [List.length_nil,zero_add] at room
  refine ⟨empty,rowsSize,ready,out,?_,?_⟩
  · simp only [replay,paid]
    rw [show r.live.length*(32*d+6) =
      r.live.length*(22*d+6)+10*(r.live.length*d) by ring]
    omega
  · simp only [replay]
    rw [show r.live.length*(5*d) = 5*(r.live.length*d) by ring] at cap
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.replay_spec
