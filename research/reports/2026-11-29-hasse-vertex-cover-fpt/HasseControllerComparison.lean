import HasseOrderComparison
import HasseSegmentClock

/-! Lift a local change in interpolation time through the actual
controller. The two runs have the same inputs to each interpolation,
including the accumulator after all preceding successful rounds.
No schedule of cuts or bound on the number of ordinary steps is needed. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- A replacement must take exactly the specified extra time on every
reachable interpolation call. Both flows see the same incoming store. -/
def CallDelay (I : Input) (q : Flow Bus) (extra : ℕ) : Prop :=
  ∀ j, ∀ B : Store Bus, (∀ x ∈ scratch, B x = []) →
    ∀ t a, Runs pairedInterpolation (rest I j B) t a → Runs q (rest I j B) t (a+extra)

theorem proper_delay (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    CallDelay I adaptiveInterpolation (Segment.offset I) := by
  intro j B clear t a run
  have test := Layout.emptyCode_unary (A := loop .size) (n := (Exec.core I).length)
    (s := rest I j B) rfl
  rw [decide_eq_false pos.ne'] at test
  have first : rest I j B (slot .a) = [] := clear (slot .a) (by simp [scratch_mem, slot])
  have second : rest I j B (slot .b) = [] := clear (slot .b) (by simp [scratch_mem, slot])
  have branch := ifFull_exact (s := rest I j B) (t := t) (c := a)
    (h := (Exec.core I).length) (n := I.n) (yes := unitCoefficient) (no := pairedInterpolation)
    rfl rfl first second (by rw [ite_eq_right lt.ne]; exact run)
  rw [min_eq_left lt.le] at branch
  exact (Runs.no (p := unitCoefficient) test branch).congr rfl (by unfold Segment.offset; omega)

/-- A common factorial and addition suffix keeps the full interpolation
cost and the exact clock difference, including on a zero accumulator. -/
theorem compare_weighted {q : Flow Bus} {s t u : Store Bus} {floor extra b : ℕ}
    (call : Compared floor extra pairedInterpolation q s t 1)
    (whole : RunsLE (roundWith pairedInterpolation) s u b) :
    Compared floor extra (roundWith pairedInterpolation) (roundWith q) s u 1 := by
  unfold roundWith at whole ⊢
  obtain ⟨_, first, _⟩ := whole.splitSeq
  exact (call.extend first).extend whole

theorem compare_round (I : Input) {q : Flow Bus} {extra : ℕ} (delay : CallDelay I q extra)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (x : ℕ) :
    Compared (callFloor I) extra pairedConsumer.round (roundWith q)
      ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
        [loop .census ↦ ulist (Loop.roundCensus I j)][.work .acc ↦ enc (Points.interpWidth I.n) x])
      ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
        [loop .census ↦ ulist (Loop.roundCensus I j)]
        [.work .acc ↦ enc (Points.interpWidth I.n) (x + Ctrl.fixedNat (Points.order I j))]) 1 := by
  let w := Points.interpWidth I.n
  let B : Store Bus := (start I)[Port.work Private.wd ↦ unary w]
    [Port.work Private.acc ↦ enc w 0][Port.work Private.acc ↦ enc w x]
  have clear : ∀ k ∈ scratch, B k = [] := by
    intro k hk
    rcases (scratch_mem k).mp hk with ⟨v, _, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl
  have entry : ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
      [loop .census ↦ ulist (Loop.roundCensus I j)][.work .acc ↦ enc w x]) = rest I j B :=
    Cons.roundStore_base loop_inj rfl rfl hj Private.wd Private.acc
      (w := w) (x := x) (C := ulist (Loop.roundCensus I j))
      (controller_disjoint (.work .wd) (by simp))
      (controller_disjoint (.work .acc) (by simp)) (by decide)
  obtain ⟨a, lo, _, run⟩ := directInterpolation_clock I I.n (hasseCover_at_most_n I)
    j hj hv B clear rfl
  have next := delay j B clear _ _ run
  rw [← entry] at run next
  have whole := pairedConsumer.round_runs I j hj hv x
  exact compare_weighted (Compared.single ((lag_floor I).trans lo) run next) whole

/-- Compare the full bodies, including all rejected tuples and the
reversal onto the value port. The first run is the unmodified program. -/
theorem compare_controller (I : Input) {q : Flow Bus} {extra : ℕ} (delay : CallDelay I q extra) :
    Compared (callFloor I) extra pairedBody (controllerWith q) (start I)
      (slots List.nil List.nil (enc (Points.interpWidth I.n) (count I)).reverse List.nil) (Exec.candidates I).card := by
  have disj := controller_disjoint (.work .acc) (by simp)
  have orders := Ctrl.orders_count loop_inj (pairedConsumer.ready_encoded I) disj
    (Points.interpWidth I.n) (pairedConsumer.ready_zero I) (pairedConsumer.round_runs I)
  have same := Loop.compare_orders loop_inj (pairedConsumer.ready_encoded I) disj
    (Points.interpWidth I.n) (pairedConsumer.ready_zero I) orders (compare_round I delay)
  have whole := pairedBody_runs I
  rw [← pairedBody_eq] at whole
  unfold Ctrl.body Ctrl.bodyOf at whole
  exact same.within (pairedConsumer.pre_runs I) whole

end HasseCounting.Stack.SampleSweep
