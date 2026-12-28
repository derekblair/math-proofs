import URMSpindleReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Discard by popping the ordered word to exhaustion. Each bit
remains on the vacated side of its own head. -/
def drainBits : List Bool → List Bool → Head × ℕ
  | [], f => (⟨[],f⟩,1)
  | b::bs, f =>
    let z := drainBits bs (b::f)
    (z.1,3+z.2)

def drain (r : Head) := drainBits r.live r.free

theorem drain_step (r : Head) :
    drain r =
      match getBit r with
      | none => (r,1)
      | some (_,q) => ((drain q).1,3+(drain q).2) := by
  obtain ⟨bs,f⟩ := r
  cases bs <;> rfl

theorem drain_eq (r : Head) :
    (drain r).1.live = [] ∧ (drain r).2 = 3*r.live.length+1 ∧
      cells (drain r).1 = cells r := by
  obtain ⟨bs,f⟩ := r
  induction bs generalizing f with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨empty,paid,space⟩ := ih (b::f)
    refine ⟨empty,?_,space.trans ?_⟩
    · change 3+(drain ⟨bs,b::f⟩).2 = 3*(bs.length+1)+1
      rw [paid]
      omega
    · simp only [cells,List.length_cons]
      omega

def pickTurn (take : Bool) (r w : Head) : Transfer :=
  if take then turn r w
  else
    let z := drain r
    ⟨z.1,w,z.2⟩

theorem pickTurn_spec (take : Bool) (r w : Head) :
    let z := pickTurn take r w
    z.src.live = [] ∧ z.dst.live = (if take then r.live.reverse ++ w.live else w.live) ∧
      z.work ≤ 5*r.live.length+1 ∧ cells z.src = cells r ∧
      cells z.dst ≤ cells w+r.live.length := by
  cases take with
  | false =>
    obtain ⟨a,c,e⟩ := drain_eq r
    have h : (drain r).2 ≤ 5*r.live.length+1 := by omega
    exact ⟨a,rfl,h,e,Nat.le_add_right _ _⟩
  | true =>
    obtain ⟨a,b,c,e,f⟩ := turn_eq r w
    exact ⟨a,b,c.le,e,f⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.drain_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.drain_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.pickTurn_spec
