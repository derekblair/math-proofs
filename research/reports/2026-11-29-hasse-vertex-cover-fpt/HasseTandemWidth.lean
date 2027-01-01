import HasseTandemCheck
import HasseWidthCursor
import HassePackedActions

/-! Compare live width instructions with the packed width index.
The index reconstructs the source of each instruction independently
of either cursor. Only the comparison uses the index. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def reach (I : Input) (depth other pos : ℕ) : Tandem I :=
  let p : Checkpoint I := ⟨origin I,aligned_start I⟩
  ⟨p.seek depth pos,p.seek other pos,by rw [Checkpoint.seek_time,Checkpoint.seek_time]⟩

theorem reach_time (I : Input) (depth other pos : ℕ) :
    (reach I depth other pos).time = min pos (pairedTicks I) := by
  let p : Checkpoint I := ⟨origin I,aligned_start I⟩
  change (p.seek depth pos).state.acc.steps = _
  rw [Checkpoint.seek_time,show p.state.acc.steps = 0 from rfl,Nat.zero_add]

/-- Prepare the route once. The argument of the returned function
is an absolute position, including all instructions before setup. -/
def predictWidth (I : Input) : ℕ → ℕ :=
  let route := widthRoute 66283 I.n (widthRest I)
  let rest := Replay.store (callCells I ⟨0,0,0⟩)
  let base := widthBoundary I.n
  fun i =>
    let x := route.point (i-base)
    Packed.actionWord (pairedCode (widthLabel pairedSite x.1)) (packWidth rest x.2)

theorem predict_width (I : Input) (h : (Exec.core I).length = 0) (j : ℕ)
    (lt : j < finishCost 66283 I.n) :
    (allCodes I)[widthBoundary I.n+j]? = some (predictWidth I (widthBoundary I.n+j)) := by
  rw [allCodes,codes,List.getElem?_map,(width_edge I h j lt).1]
  dsimp only [predictWidth]
  rewrite [Nat.add_sub_cancel_left,Packed.action_word]; rfl

def checkWidth (I : Input) (depth other startPos n : ℕ) :=
  let p := reach I depth other (widthBoundary I.n+startPos)
  p.checkBlock depth n (predictWidth I)

/-- Any subinterval, including the last failed read or an empty
window at the exit. No success or supplied state hypothesis. -/
theorem check_width (I : Input) (h : (Exec.core I).length = 0) (depth other startPos n : ℕ)
    (fits : startPos+n ≤ finishCost 66283 I.n) :
    let r := checkWidth I depth other startPos n
    let stop := widthBoundary I.n+startPos+n
    r.1.time = stop ∧ r.2 = (stop,true) := by
  have pos : 0 < finishCost 66283 I.n := by
    unfold finishCost
    exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283)
  have hit := predict_width I h (finishCost 66283 I.n-1) (by omega)
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [(capture_all I).2] at bound
  let p := reach I depth other (widthBoundary I.n+startPos)
  have time : p.time = widthBoundary I.n+startPos := by
    unfold p
    rw [reach_time,min_eq_left (by omega)]
  have room : p.time+n ≤ pairedTicks I := by omega
  have pass : (p.checkBlock depth n (predictWidth I)).2 = (p.time+n,true) := by
    apply (p.check_block depth n (predictWidth I)).mpr
    refine ⟨room,?_⟩
    intro j lt
    rw [time,Nat.add_assoc]
    exact predict_width I h (startPos+j) (by omega)
  have endTime : (p.checkBlock depth n (predictWidth I)).1.time = p.time+n :=
    (p.block_spec depth n (.words (compareOne (predictWidth I))) (p.time,true)).1.trans
      (min_eq_left room)
  rw [time] at endTime pass
  exact ⟨endTime,pass⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
