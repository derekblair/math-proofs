import URMInsideStage

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks)
open KeyBits
variable {b : ℕ}

/-- Beyond the source, count both tag reads, their finished save
head and the turn onto the restored payload. Beyond that same source
and the supplied timer, keep the scratch of the two field reads. -/
def routeExtra (t s : Head) (i : ℕ) :=
  let h := (header s).1
  let z := stage t h.source
  let tags := max (tagCut s false i) (tagCut s true i)
  let back := turnCut h.kept z.source i
  let ends := max tags (max (tagCells h) back)
  (ends - cells s) + (stageCut t h.source i - (cells t+cells h.source))

theorem routeExtra_le (t : Head) (ht : t.live = marks b)
    (n m : ℕ) (xs f : List Bool) (i : ℕ) :
    routeExtra t ⟨headBits n m ++ xs,f⟩ i ≤ (headBits n m).length+8*b := by
  let p := headBits n m
  let x : Head := ⟨xs,p.reverse ++ f⟩
  have first := tagged n m xs f false i
  have second := tagged n m xs f true i
  have middle := stageCut_le t x ht i
  have back := turnCut_le ⟨p.reverse,[]⟩ x i f rfl
  have restore : (stage t x).source = x := stage_exact t x ht
  simp only [x,p] at restore
  simp only [routeExtra,header_eq,restore,tagCells,x,p,cells,List.length_reverse,
    List.length_nil,List.length_append] at first second middle back ⊢
  omega

def headerSize (u : State b) := (headBits (u.1+1) u.2.1).length

theorem markedExtra_le (t : Head) (ht : t.live = marks b) (u : State b) (i : ℕ) :
    routeExtra t (marked u [] []) i ≤ headerSize u + 8*b := by
  rw [marked_eq]
  exact routeExtra_le t ht _ _ _ _ _

/-- Peak and final allocation of the extra three heads used to
copy the width. Even the two empty scratch heads are retained. -/
def forkExtra (a : Head) (i : ℕ) :=
  let cut := Spindle.ForkStep.size (Spindle.ForkStep.after .one i
    (Spindle.ForkStep.start a [] [] []))
  max cut (Spindle.forkSize (clock a)) - cells a

theorem forkExtra_le (a : Head) (i : ℕ) : forkExtra a i ≤ 3*a.live.length := by
  have cut := (Spindle.ForkStep.room .one a [] [] []).1 i
  have finish : Spindle.forkSize (clock a) ≤ cells a+3*a.live.length := by
    rw [clock,Spindle.ForkStep.execute_one]
    simpa only [List.length_nil,add_zero] using
      (Spindle.forkHeads_spec (fun _ _ => true) a [] [] []).2.2.2.2.2
  simp only [Spindle.ForkStep.capacity,List.length_nil,Nat.zero_max] at cut
  unfold forkExtra
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.routeExtra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.markedExtra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.forkExtra_le
