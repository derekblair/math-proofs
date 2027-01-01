import HasseSegmentHistory
import HasseProperClock

/-! Every proper nonempty core admits a common schedule for the two
executable checkers. Construct it from the successful trials of the
order loop, without evaluating the interpolation duration. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

variable {I : Input} {y : List Bool}

/-- Follow the compiled dispatch up to, but excluding, the first
instruction of the common interpolation code. -/
theorem dispatch {L : Type} {P : Program Bus L} (a : Site P adaptiveInterpolation)
    (pos : 0 < (Exec.core I).length) (lt : (Exec.core I).length < I.n) (d : Cut) :
    Trace P (some a.beginAt) (before I d) (some a.no.right.no.beginAt) (before I d)
      (offset I) := by
  let s := before I d
  have test := Layout.emptyCode_unary (A := loop .size) (n := (Exec.core I).length)
    (s := s) rfl
  rw [decide_eq_false pos.ne'] at test
  have cmp := cmpFlow_runs (X := loop .size) (Y := loop .width)
    (X' := slot .a) (Y' := slot .b) (R := slot .z) (by constructor <;> decide)
    (· == .eq) (s := s) (x := (Exec.core I).length) (y := I.n) rfl rfl rfl rfl
  rw [Odometer.compare_eq_eq, decide_eq_false lt.ne, min_eq_left lt.le] at cmp
  have pop : execute (Odometer.popCode (slot .z)) (s[slot .z ↦ false :: s (slot .z)]) =
      (some false,s) := by simp [Odometer.popCode, execute]
  have tr := ((a.takeNo test).append (cmp.trace a.no.left.placed)).append
    (a.no.right.takeNo pop)
  rw [offset, show 3*(Exec.core I).length+5 = 1+(3*(Exec.core I).length+3+1) by omega]
  exact tr

theorem track_call (pos : 0 < (Exec.core I).length) (lt : (Exec.core I).length < I.n)
    (d : Cut) (good : Valid I d) (zero : d.steps = 0) (sum : d.acc = Loop.subtotal I d.index) :
    Tracks (history I y) pairedSite (controllerSite adaptiveInterpolation)
      (before I d) (afterCall I d) ([d.index]) := by
  obtain ⟨cost, clock, _, _⟩ := clock_exists I I.n (hasseCover_at_most_n I)
  refine ⟨⟨cost d, clock d good⟩, ?_⟩
  intro xs tail
  obtain ⟨last, ds, order, sums, left, right⟩ := tail
  refine ⟨last, d :: ds, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc] at order
    exact order
  · simp only [List.map_cons, sum, sums]
  · exact Continues.cut (site := pairedSite) d good (by rw [zero]; exact .refl) left
  · exact Continues.cut (site := adaptiveSite) d good
      (by rw [zero, Nat.zero_add]; exact dispatch (controllerSite adaptiveInterpolation) pos lt d)
      right

/-- The store computed by the checker agrees with the consumer on
every stack, including the tuple, census and current accumulator. -/
theorem before_eq (d : Cut) (hj : d.index < Loop.rounds I) :
    ((Ctrl.roundStore loop I (pairedConsumer.ready I) d.index)
      [loop .census ↦ ulist (Loop.roundCensus I d.index)]
      [.work .acc ↦ enc (Points.interpWidth I.n) d.acc]) = before I d := by
  refine (Cons.roundStore_base loop_inj rfl rfl hj Private.wd Private.acc
    (w := Points.interpWidth I.n) (x := d.acc) (C := ulist (Loop.roundCensus I d.index))
    (controller_disjoint (.work .wd) (by simp))
    (controller_disjoint (.work .acc) (by simp)) (by decide)).trans ?_
  funext k
  cases k with
  | work v => cases v <;> rfl
  | _ => rfl

section
variable (other : Flow Bus)
variable (H : History pairedCode (framed (controllerEntry other) (controllerWith other).body))

/-- The call is the only part of the history argument that depends on
the second program. The paired program can also track itself. -/
def CallHistory (I : Input) : Prop :=
  ∀ d : Cut, Valid I d → d.steps = 0 → d.acc = Loop.subtotal I d.index →
    Tracks H pairedSite (controllerSite other) (before I d) (afterCall I d) ([d.index])

theorem track_weighted {s t u : Store Bus} {n j : ℕ}
    (call : Tracks H pairedSite (controllerSite other) s t ([j]))
    (whole : RunsLE (roundWith pairedInterpolation) s u n) :
    Tracks H (roundSite pairedInterpolation) (roundSite other)
      s u ([j]) := by
  unfold roundWith at whole
  obtain ⟨_, first, _⟩ := whole.splitSeq
  exact Tracks.extend (a := roundSite pairedInterpolation) (b := roundSite other)
    (Tracks.extend (a := (roundSite pairedInterpolation).left)
      (b := (roundSite other).left) call first) whole

theorem track_round (calls : CallHistory other H I)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) :
    Tracks H (roundSite pairedInterpolation) (roundSite other)
      ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
        [loop .census ↦ ulist (Loop.roundCensus I j)]
        [.work .acc ↦ enc (Points.interpWidth I.n) (Loop.subtotal I j)])
      ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
        [loop .census ↦ ulist (Loop.roundCensus I j)]
        [.work .acc ↦ enc (Points.interpWidth I.n)
          (Loop.subtotal I j + Ctrl.fixedNat (Points.order I j))]) ([j]) := by
  let d : Cut := ⟨0, j, Loop.subtotal I j⟩
  have hit := calls d ⟨hj, hv⟩ rfl rfl
  rw [← before_eq d hj] at hit
  exact track_weighted other H hit (pairedConsumer.round_runs I j hj hv (Loop.subtotal I j))

theorem track_controller (calls : CallHistory other H I) :
    Tracks H
      (Site.body pairedBody (controllerEntry pairedInterpolation))
      (Site.body (controllerWith other) (controllerEntry other)) (start I)
      (slots List.nil List.nil (enc (Points.interpWidth I.n) (count I)).reverse List.nil) (Loop.indices I) := by
  let a := Site.body pairedBody (controllerEntry pairedInterpolation)
  let b := Site.body (controllerWith other) (controllerEntry other)
  have disj := controller_disjoint (.work .acc) (by simp)
  have orders := Ctrl.orders_count loop_inj (pairedConsumer.ready_encoded I) disj
    (Points.interpWidth I.n) (pairedConsumer.ready_zero I) (pairedConsumer.round_runs I)
  have tracked := Loop.track_orders (H := H) (r := loop)
    (p := roundWith pairedInterpolation) (q := roundWith other)
    a.right.left b.right.left loop_inj
    (pairedConsumer.ready_encoded I) disj (Points.interpWidth I.n) (pairedConsumer.ready_zero I)
    orders (track_round other H calls)
  have whole := pairedBody_runs I
  rw [← pairedBody_eq] at whole
  unfold Ctrl.body Ctrl.bodyOf at whole
  exact Tracks.within (a := a) (b := b) tracked (pairedConsumer.pre_runs I) whole

/-- Carry the history from the two halt labels to both headers. -/
theorem track_frame (calls : CallHistory other H I)
    (terminal : H.holds none none (slots List.nil List.nil List.nil (encodeCount (count I))) (Loop.indices I)) :
    H.holds (some .header) (some .header) (slots (encodeInput I) List.nil List.nil List.nil) List.nil := by
  have body := track_controller other H calls
  obtain ⟨pad, hw⟩ := pad_word (enc (Points.interpWidth I.n) (count I))
  rw [Routines.value_enc_nat _ _ (Points.interpWidth_count I)] at hw
  have done := H.back
    (HasseCounting.Stack.emit (controllerEntry pairedInterpolation) pairedBody.body (count I) pad)
    (HasseCounting.Stack.emit (controllerEntry other) (controllerWith other).body (count I) pad)
    terminal
  have mid := body.lift List.nil (by
    rw [List.nil_append, hw, List.reverse_append, List.reverse_replicate]
    exact done)
  have left := split_header (controllerEntry pairedInterpolation) pairedBody.body I.n
    (comparisonBits I) List.nil
  have right := split_header (controllerEntry other) (controllerWith other).body I.n
    (comparisonBits I) List.nil
  rw [List.append_nil] at left right
  rw [encodeInput, List.append_assoc, List.singleton_append]
  exact H.back left right mid

end

/-- These are the actual Boolean checks from the encoded input, with
a single list of distances and a single final segment for both runs. -/
theorem complete (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    ∃ (last : ℕ) (ds : List Cut), ds.map Cut.index = Loop.indices I ∧
      ds.map Cut.acc = (Loop.indices I).map (Loop.subtotal I) ∧
      both I (encodeCount (count I)) last ds = true := by
  apply Finishes.checks
  exact track_frame adaptiveInterpolation (history I (encodeCount (count I)))
    (track_call (y := encodeCount (count I)) pos lt) (finished I (encodeCount (count I)))

/-- The segment verifier characterizes the encoded answer by existence
of a schedule. Only the soundness direction takes a proposed schedule. -/
theorem accepts_iff (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (word : List Bool) :
    (∃ last ds, both I word last ds = true) ↔ word = encodeCount (count I) := by
  constructor
  · rintro ⟨_, _, ok⟩
    exact (both_cutoffs ok).1
  · rintro rfl
    obtain ⟨last, ds, _, _, ok⟩ := complete I pos lt
    exact ⟨last, ds, ok⟩

end HasseCounting.Stack.SampleSweep.Segment
