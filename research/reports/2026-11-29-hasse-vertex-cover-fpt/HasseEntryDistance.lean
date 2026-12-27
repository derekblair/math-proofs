import HasseEntryHalt

/-! Locate the first instruction of the sole paired interpolation
by tracing the header, width, cover, empty trial and census. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def entryDistance (n : ℕ) :=
  (5*n^4 + 5*n^3 + 36*n^2 + 106*n + 126) / 2

private theorem first_cost (I : Input) (h : (Exec.core I).length = 0) :
    26*I.n+24 + (1+(2+1) + (Loop.frontTicks I +
      ((Points.interpWidthCost I.n + (3*Points.interpWidth I.n+2)) + (I.n+1)))) =
        entryDistance I.n := by
  have front : Loop.frontTicks I = Cover.coverTicks I + 7 := by
    rw [Loop.frontTicks, List.length_eq_zero_iff.mp h] <;> rfl
  have twice : 2 * (26*I.n+24 + (1+(2+1) + (Loop.frontTicks I +
      ((Points.interpWidthCost I.n + (3*Points.interpWidth I.n+2)) + (I.n+1))))) =
      5*I.n^4 + 5*I.n^3 + 36*I.n^2 + 106*I.n + 126 := by
    rw [front]
    unfold Points.interpWidthCost Points.interpWidth Layout.mulUCost
    calc
      _ = 2 * Cover.coverTicks I + (10*I.n^2 + 68*I.n + 102) := by ring
      _ = _ := by rw [Cover.zero_cover I h]; ring
  unfold entryDistance
  omega

private theorem first_census (I : Input) (h : (Exec.core I).length = 0) :
    Runs (Census.censusFlow (loop ∘ Loop.cenReg)) (Loop.start loop I (pairedConsumer.ready I))
      (before I ⟨0,0,0⟩) (26*I.n+24) := by
  let s := Loop.start loop I (pairedConsumer.ready I)
  have hs := Loop.Encoded.ready loop_inj (pairedConsumer.ready_encoded I)
  have word : Loop.tuple I 0 = [] := by rw [Loop.tuple, h] <;> rfl
  have c := (Census.censusFlow_metered (loop ∘ Loop.cenReg)
    (loop_inj.comp Loop.cenReg_injective) (Loop.tuple_lt I 0) (Loop.length_tuple I 0)
    (by rw [word]; exact List.nodup_nil) hs.census (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide))).run
  have store : Function.update s (loop .census) (ulist (Loop.roundCensus I 0)) =
      before I ⟨0,0,0⟩ := by
    funext x
    cases x with
    | work v => cases v <;> rfl
    | _ => rfl
  exact c.congr store (by rw [word, zero_census I h])

/-- The time is independent of the interpreter's search and the
interpolation clock. The final state is still at the first grid test. -/
theorem first_entry (I : Input) (h : (Exec.core I).length = 0) :
    Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some pairedSite.beginAt) (before I ⟨0,0,0⟩) (entryDistance I.n) := by
  let root := Site.body pairedBody (controllerEntry pairedInterpolation)
  let sweep := root.right.left.right.left
  let trial := sweep.loopBody.left
  let s := Loop.start loop I (pairedConsumer.ready I)
  have hs := Loop.Encoded.ready loop_inj (pairedConsumer.ready_encoded I)
  have go : execute (Odometer.running (loop .F)) s = (some true,s) := by
    have empty : s (loop .F) = [] := hs.empty _ (by decide)
    simp [Odometer.running, execute, empty]
  have scan : Runs (Loop.trialScan loop) s s 2 := by
    have word : s (loop .word) = [] := by
      change Loop.start loop I (pairedConsumer.ready I) (loop .word) = []
      rw [hs.word, Loop.tuple, h] <;> rfl
    have aux : s (loop .P) = [] := hs.empty _ (by decide)
    refine Runs.seq (a := 1) (b := 1) (t := s) (.exit ?_) (.exit ?_)
    · simp [peekCode, execute, word]
    · simp [peekCode, execute, aux]
  have test : execute (Odometer.emptyCode (loop .Bad)) s = (some true,s) := by
    have empty : s (loop .Bad) = [] := hs.empty _ (by decide)
    simp [Odometer.emptyCode, execute, empty]
  have header := split_header (controllerEntry pairedInterpolation) pairedBody.body I.n
    (comparisonBits I) []
  rw [List.append_nil] at header
  have prep := (prepare_exact I).trace root.left.placed
  have front := (Loop.front_metered loop_inj (pairedConsumer.ready_encoded I)).run
  have setup := (header.append prep).append (front.trace root.right.left.left.placed)
  have tests := ((sweep.repeatStep go).append (scan.trace trial.left.placed)).append
    (trial.right.left.takeYes test)
  have census := (first_census I h).trace trial.right.left.yes.left.placed
  rw [encodeInput, List.append_assoc, List.singleton_append, ← first_cost I h]
  exact (setup.append tests).append census

end HasseCounting.Stack.SampleSweep.Segment
