import URMSpindleFork
import URMSpindleSplitClip
import URMRawCharge

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)

def strips (x : Clip) : Strips :=
  ⟨x.flag.live,x.field.ordered.live,x.field.source.live⟩

/-- A supplied copy can be consumed after a selector pass. -/
def sliceHead (t x : Head) : Clip :=
  let a := clip t x
  let b := extractField a.field
  ⟨a.flag,b.1,a.work+b.2⟩

theorem sliceHead_spec (t x : Head) :
    let z := sliceHead t x
    strips z = Raw.parts t.live x.live ∧ released z.field ∧
      z.work ≤ 23*t.live.tail.tail.length+15 ∧
      cells z.flag+footprint z.field ≤ cells t+cells x+1+4*t.live.tail.tail.length := by
  obtain ⟨flag,clock,pos,cost,space⟩ := clip_spec t x
  obtain ⟨clean,key,coeff,fee,cap⟩ := extract_spec (clip t x).field ⟨rfl,rfl,rfl,rfl⟩ rfl
  rw [clock,pos] at key coeff
  rw [clock] at fee cap
  refine ⟨?_,clean,?_,?_⟩
  · simp only [strips,sliceHead,flag,key,coeff,Raw.parts]
  · simp only [sliceHead]
    omega
  · simp only [sliceHead]
    omega

structure Scored where
  socket : Head
  left : Head
  right : Head
  output : Clip
  work : ℕ

def scoreSize (z : Scored) :=
  cells z.socket+cells z.left+cells z.right+(cells z.output.flag+footprint z.output.field)

def scoreHeads (s x : Head) : Scored :=
  let a := copyHead s [] [] []
  let b := sliceHead a.made x
  ⟨a.kept,a.left,a.right,b,a.work+b.work⟩

theorem scoreHeads_spec (s x : Head) :
    let z := scoreHeads s x
    z.socket = s ∧ strips z.output = Raw.parts s.live x.live ∧
      z.left.live = [] ∧ z.right.live = [] ∧ released z.output.field ∧
      z.work ≤ Raw.splitFee s.live.length ∧
      scoreSize z ≤ cells s+cells x+7*s.live.length+1 := by
  obtain ⟨back,data,fee⟩ := copyHead_eq s [] [] []
  obtain ⟨_,_,l,r,_,size⟩ := forkHeads_spec (fun _ x => x) s [] [] []
  obtain ⟨eq,clean,cost,room⟩ := sliceHead_spec (copyHead s [] [] []).made x
  rw [data] at eq cost room
  simp only [List.length_tail] at cost room
  refine ⟨back,eq,l,r,clean,?_,?_⟩
  · simp only [scoreHeads,fee,Raw.splitFee]
    omega
  · change forkSize (copyHead s [] [] []) ≤ cells s+0+0+0+3*s.live.length at size
    unfold forkSize at size
    simp only [scoreSize,scoreHeads]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.sliceHead_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.scoreHeads_spec
