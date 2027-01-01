import HasseWidthPackets

/-! The twelve packets have a closed duration. For a submission of
this length, compare the live packet reader with the packed prediction
at every offset, without assuming strict acceptance or a stopping time. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Reduce the 101 band areas only. Never reduce the expanded list. -/
theorem duration :
    ((plan 66283).flatMap Packet.words).length = finishCost 66283 0 := by
  have count := charge_eq ((plan 66283).map Prod.snd) 0
  rw [Nat.zero_add,List.flatMap_map] at count
  have cost : ((plan 66283).map Prod.snd).foldl charge 0 = finishCost 66283 0 := by
    decide +kernel
  exact count.symm.trans cost

variable {I : Input}

/-- A cut may be inside a row. The next comparison begins exactly
at the old endpoint, regardless of the guides or grouping. -/
theorem window (p : Tandem I) (xs : List Packet) (h : (Exec.core I).length = 0)
    (offset : ℕ) (start : p.time = widthBoundary I.n + offset)
    (fits : offset + (xs.flatMap Packet.words).length ≤ finishCost 66283 I.n) :
    let zs := xs.flatMap Packet.words
    (∃ v, p.receive xs = some v ∧ v.acc.steps = p.time + zs.length) ↔
      ∀ j < zs.length, zs[j]? = some (Tandem.predictWidth I (p.time+j)) := by
  let zs := xs.flatMap Packet.words
  let rest := (allCodes I).drop p.time
  have predicted (j : ℕ) (lt : j < zs.length) :
      rest[j]? = some (Tandem.predictWidth I (p.time+j)) := by
    have bound : offset+j < finishCost 66283 I.n := by
      change j < (xs.flatMap Packet.words).length at lt
      omega
    unfold rest
    rw [List.getElem?_drop,start,Nat.add_assoc]
    exact Tandem.predict_width I h (offset+j) bound
  have split (ys : List ℕ) :
      (∃ v, p.receive xs = some v ∧ (allCodes I).drop v.acc.steps = ys) ↔ rest = zs ++ ys := by
    rewrite [p.receive_stream xs 0 ys,Tandem.consume_stream,List.flatMap_map]; rfl
  constructor
  · rintro ⟨v,pass,_⟩ j lt
    have eq := (split ((allCodes I).drop v.acc.steps)).mp ⟨v,pass,rfl⟩
    have hit := predicted j lt
    rw [eq,List.getElem?_append_left (show j < zs.length from lt)] at hit
    exact hit
  · intro all
    have front : rest.take zs.length = zs := by
      apply List.ext_getElem?
      intro j
      by_cases lt : j < zs.length
      · rw [List.getElem?_take_of_lt lt,predicted j lt]
        exact (all j lt).symm
      · have past : zs.length ≤ j := not_lt.mp lt
        have short : (rest.take zs.length).length ≤ j := by
          rw [List.length_take]
          exact (min_le_left _ _).trans past
        rw [List.getElem?_eq_none short,List.getElem?_eq_none past]
    have eq : rest = zs ++ rest.drop zs.length := by
      exact (List.take_append_drop zs.length rest).symm.trans
        (congrArg (· ++ rest.drop zs.length) front)
    obtain ⟨v,ok,_⟩ := (split _).mpr eq
    obtain ⟨valid,words⟩ := p.lead.valid.retry_sound (xs := xs) (eq := pairedMatch) ok
    have size := congrArg List.length words
    simp only [unread,List.length_map,List.length_drop,List.length_append] at size
    have left := p.lead.valid.le
    have right := valid.le
    refine ⟨v,ok,?_⟩
    change v.acc.steps = p.lead.state.acc.steps + (xs.flatMap Packet.words).length
    omega

theorem plan_iff (p : Tandem (Points.antichain 0)) (start : p.time = widthBoundary 0) :
    let zs := (plan 66283).flatMap Packet.words
    (∃ v, p.receive (plan 66283) = some v ∧ v.acc.steps = p.time + finishCost 66283 0) ↔
      ∀ j < finishCost 66283 0, zs[j]? = some (Tandem.predictWidth (Points.antichain 0) (p.time+j)) := by
  have h := (emptyCore_iff (Points.antichain 0)).mpr (Points.antichain_cover 0)
  have fits : 0 + ((plan 66283).flatMap Packet.words).length ≤ finishCost 66283 0 := by
    rewrite [Nat.zero_add,duration]; exact le_rfl
  have pass := window p (plan 66283) h 0 start fits
  dsimp only at pass
  rw [duration] at pass
  exact pass

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
