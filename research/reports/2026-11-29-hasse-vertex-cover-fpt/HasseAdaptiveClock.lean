import HasseHaltClock

/-! Include both shortcut branches in the adaptive time. The test for
the empty core takes priority even if there are no labels. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

def bypassTicks (I : Input) :=
  if (Exec.core I).length = 0 then shortcutCost I.n else fullCost I.n

theorem bypass_prices (I : Input)
    (skip : ¬ (0 < (Exec.core I).length ∧ (Exec.core I).length < I.n)) :
    CallPrices I adaptiveInterpolation (fun _ => bypassTicks I) := by
  intro d _
  refine ⟨1, ?_⟩
  have test := Layout.emptyCode_unary (A := loop .size) (n := (Exec.core I).length)
    (s := before I d) rfl
  have one := Arith.oneWord_runs (W := Port.work Private.wd) (W' := slot .tmp)
    (A := .work .out) (by decide) (I.n*I.n+1) (s := before I d) rfl rfl rfl
  by_cases h : (Exec.core I).length = 0
  · rw [decide_eq_true h] at test
    rw [bypassTicks, ite_eq_left h]
    exact Runs.yes test one
  have le : (Exec.core I).length ≤ I.n := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (vertex_card I)
  have f : (Exec.core I).length = I.n := by omega
  rw [decide_eq_false h] at test
  rw [bypassTicks, ite_eq_right h]
  have branch := ifFull_exact (s := before I d) (t := Function.update (before I d)
    (.work .out) (enc (Points.interpWidth I.n) 1)) (c := 3*(I.n*I.n+1)+7)
    (h := (Exec.core I).length) (n := I.n) (yes := unitCoefficient) (no := pairedInterpolation)
    rfl rfl rfl rfl (by rw [ite_eq_left f]; exact one)
  rw [f, min_self] at branch
  exact (Runs.no (p := unitCoefficient) test branch).congr rfl (by
    dsimp only [fullCost, shortcutCost]
    omega)

def adaptiveTicks (I : Input) :=
  if 0 < (Exec.core I).length ∧ (Exec.core I).length < I.n then
    pairedTicks I + (Exec.candidates I).card * offset I
  else outsideTicks I + ((Loop.indices I).map fun _ => bypassTicks I).sum

theorem adaptive_time (I : Input) : (adaptiveLiteral I).result.last = adaptiveTicks I := by
  unfold adaptiveTicks
  split
  · rename_i proper
    rw [← paired_time I]
    exact (literal_times I proper.1 proper.2 (interpolation_clock I)).2
  rename_i skip
  have body : RunsLE adaptiveBody (start I)
      (slots [] [] (enc (Points.interpWidth I.n) (count I)).reverse [])
      (Ctrl.cost loop (.work .acc) adaptiveConsumer I) := by
    rw [← adaptiveBody_eq]
    exact Ctrl.body_runs loop (.work .acc) loop_inj rfl rfl
      (controller_disjoint (.work .acc) (by simp)) ⟨.acc, rfl⟩ adaptiveConsumer I
  have run := controller_exact (priced_orders (bypass_prices I skip)
    (b := adaptiveConsumer.roundCost I) (adaptiveConsumer.round_runs I)) body
  exact congrArg Schedule.last (doubling_spec (adaptive_reaches I) (literal_cutoff run)).1

theorem adaptive_budget (I : Input) (fuel : ℕ) (word : List Bool) :
    Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm (encodeInput I) (some word) fuel) ↔
      adaptiveTicks I ≤ fuel ∧ word = encodeCount (count I) := by
  rw [← adaptive_time I]
  exact (adaptiveLiteral_spec I).2.2.2 fuel word

end HasseCounting.Stack.SampleSweep.Segment
