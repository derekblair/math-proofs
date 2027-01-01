import URMPeakWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head getBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks)

/-- Use the actual width and output returned from the bag pass for
the edge pass. Charge the parked header or bag throughout each walk,
including the vacated bag save stack throughout the edge pass. -/
def clockCut (a d h : Head) (i : ℕ) :=
  let l := Stride.walk false a.live a.free [] d [] 0
  let x := walkCut i false a.live a.free [] d [] + cells h
  match getBit h with
  | none => x
  | some (_,s) => max x (walkCut i true s.live s.free [] l.width l.out + cells l.source + a.live.length)

theorem clockCut_le (a d : Head) (n m : ℕ) (g : List Bool) (i : ℕ) :
    let h : Head := ⟨(headBits (n+1) m).reverse,g⟩
    let b := a.live.length
    let w := d.live.length
    clockCut a d h i ≤ cells a+cells d+cells h+b+m+3*w+
      (b*(2+w)+m*(1+3*w)) := by
  have left : Stride.walk false a.live a.free [] d [] 0 =
      ⟨a,d,marks (a.live.length*(2+d.live.length)),a.live.length*(23*d.live.length+21)+2⟩ := by
    simpa only [List.nil_append,List.reverse_nil,List.length_nil,mul_zero,
      zero_add,add_zero] using Stride.bag_walk a.live a.free [] d 0 0
  have bag := walkBag_le a.live a.free [] d 0 i
  have edge := walkEdge_le m (marks (n+1)) (false::g) [] d (a.live.length*(2+d.live.length)) i
  have empty : marks 0 = [] := rfl
  simp only [clockCut,left,reverse_header,getBit,empty,List.nil_append,cells,
    List.length_nil,List.length_cons] at bag edge ⊢
  omega

/-- This bound keeps the temporary cells from the clock even while
the payload reader is running. Width scratch is reused between
stamps. There is a distinct save allowance for each walk. -/
def loadCut (a d x : Head) (i : ℕ) :=
  let h := header x
  let t := rowClock a d h.1.kept
  let tags := max (tagCut x false i) (tagCut x true i) + cells a + cells d
  let writer := cells h.1.source + clockCut a d h.1.kept i
  let read := max (collectCut t.1 h.1.source h.1.kept false i)
    (collectCut t.1 h.1.source h.1.kept true i)
  let keep := cells a+cells d+a.live.length+h.1.kept.live.length+3*d.live.length
  max tags (max writer (read+keep))

theorem loadCut_le (a d : Head) (n m : ℕ) (xs f : List Bool) (i : ℕ) :
    let p := headBits (n+1) m
    let x : Head := ⟨p ++ xs,f⟩
    let b := a.live.length
    let w := d.live.length
    let W := b*(2+w)+m*(1+3*w)
    loadCut a d x i ≤ cells x+cells a+cells d+2*p.length+b+3*w+5*W := by
  have first := tagged (n+1) m xs f false i
  have second := tagged (n+1) m xs f true i
  have writer := clockCut_le a d n m [] i
  have timerEq := (rowClock_eq a d rfl rfl n m []).1
  let W := a.live.length*(2+d.live.length)+m*(1+3*d.live.length)
  have run := saved_le W (headBits (n+1) m) xs f false i
  have back := saved_le W (headBits (n+1) m) xs f true i
  have len : m ≤ (headBits (n+1) m).length := by
    simp only [headBits,List.length_append,KeyBits.tag_length,List.length_nil]
    omega
  simp only [loadCut,header_eq,timerEq,W,cells,List.length_append,List.length_reverse,
    List.length_nil] at first second writer run back ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.clockCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.loadCut_le
