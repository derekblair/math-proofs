import HasseInputClock
import HasseInterpolationSite
import HasseSparseReplay

/-! Replay the actual code between calls. A proposed cut gives an
ordinary step count, a tuple index and the current accumulator. Check
the complete incoming configuration. The only shortcut is a theorem
about the original interpolation flow on exactly that configuration.
The caller supplies neither a return label nor the value to write. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

structure Cut where
  steps : ℕ
  index : ℕ
  acc : ℕ

def parked (I : Input) (d : Cut) : Store Bus
  | .work .acc => enc (Points.interpWidth I.n) d.acc
  | _ => []

def before (I : Input) (d : Cut) : Store Bus :=
  Cons.staged loop I d.index (.work .wd) (Points.interpWidth I.n) (parked I d)

def resultWord (I : Input) (d : Cut) : List Bool :=
  enc (Points.interpWidth I.n) (ConvolutionReplay.sparseValue (Points.order I d.index))

def afterCall (I : Input) (d : Cut) : Store Bus :=
  Function.update (before I d) (.work .out) (resultWord I d)

def Valid (I : Input) (d : Cut) : Prop :=
  d.index < Loop.rounds I ∧ Loop.valid I d.index = true

instance (I : Input) (d : Cut) : Decidable (Valid I d) := by
  unfold Valid
  infer_instance

/-- The clock is shared by every placement of this call. It is
existential because replay does not measure the skipped transitions. -/
def Clock (I : Input) (cost : Cut → ℕ) : Prop :=
  ∀ d, Valid I d → Runs pairedInterpolation (before I d) (afterCall I d) (cost d)

theorem clock_exists (I : Input) (k : ℕ) (hk : hasCoverAtMost I k) :
    ∃ cost, Clock I cost ∧ (∀ d, callFloor I ≤ cost d) ∧ ∀ d, cost d ≤
      (Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8 := by
  let bound := (Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8
  have one (d : Cut) : ∃ t, callFloor I ≤ t ∧ t ≤ bound ∧
      (Valid I d → Runs pairedInterpolation (before I d) (afterCall I d) t) := by
    by_cases h : Valid I d
    · have clear : ∀ x ∈ scratch, parked I d x = [] := by
        intro x hx
        rcases (scratch_mem x).mp hx with ⟨u, _, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rfl
      obtain ⟨t, lo, le, run⟩ := directInterpolation_clock I k hk d.index h.1 h.2 (parked I d) clear rfl
      rw [ConvolutionReplay.sparseValue_num] at run
      exact ⟨t, (lag_floor I).trans lo, le, fun _ => run⟩
    · have big : lagFactor k ≤ Points.gridFactor k + pointFactor pairedPrograms k :=
        (Nat.le_add_left _ (sweepFactor pairedPrograms k)).trans (Nat.le_add_left _ _)
      have hi := (lag_charge _ _ _).trans (lag_bound I hk)
      exact ⟨callFloor I, le_rfl, (lag_floor I).trans (hi.trans (Nat.mul_le_mul_right _ big)),
        fun hd => (h hd).elim⟩
  choose cost lo le run using one
  exact ⟨cost, run, lo, le⟩

variable {L : Type} {P : Program Bus (Label L)}

def atCall (site : Site P pairedInterpolation) (I : Input) (d : Cut)
    (r : ℕ × Option (Label L) × Replay.Cells Bus) : Bool :=
  ((r.1 == 0 && atInterpolation site r.2.1) && decide (Valid I d)) &&
    decide (∀ x, Replay.store r.2.2 x = before I d x)

theorem atCall_iff (site : Site P pairedInterpolation) (I : Input) (d : Cut)
    (r : ℕ × Option (Label L) × Replay.Cells Bus) :
    atCall site I d r = true ↔
      ((r.1 = 0 ∧ r.2.1 = some (pairedInterpolation.entry site.addr site.next)) ∧ Valid I d) ∧
        Replay.store r.2.2 = before I d := by
  simp only [atCall, Bool.and_eq_true, beq_iff_eq, atInterpolation_eq, decide_eq_true_eq,
    funext_iff]

/-- The extra steps per call account for the adaptive dispatch. A
segment ending before or after the entry fails the label check. The
last segment must consume its fuel exactly at the halt transition. -/
def replay (site : Site P pairedInterpolation) (I : Input) (y : List Bool)
    (extra last : ℕ) : List Cut → Option (Label L) → Replay.Cells Bus → Bool
  | [], pc, cells =>
    let r := Replay.run P last pc cells
    r.1 == 0 && Replay.accepts r y
  | d :: ds, pc, cells =>
    let r := Replay.run P (d.steps + extra) pc cells
    atCall site I d r && replay site I y extra last ds (some site.next)
      (Replay.write (.work .out) (resultWord I d) r.2.2)

def check (site : Site P pairedInterpolation) (I : Input) (y : List Bool)
    (extra last : ℕ) (ds : List Cut) : Bool :=
  replay site I y extra last ds (some .header) (Replay.initial Private (encodeInput I))

/-- Excludes all calls and the per-call dispatch offset. -/
def outside (last : ℕ) (ds : List Cut) := last + (ds.map Cut.steps).sum

theorem replay_trace (site : Site P pairedInterpolation) (I : Input) (y : List Bool)
    (extra last : ℕ) (ds : List Cut) (pc : Option (Label L)) (cells : Replay.Cells Bus)
    {cost : Cut → ℕ} (hc : Clock I cost)
    (ok : replay site I y extra last ds pc cells = true) :
    Trace P pc (Replay.store cells) none (slots [] [] [] y)
      (outside last ds + (ds.map cost).sum + ds.length * extra) := by
  induction ds generalizing pc cells with
  | nil =>
    simp only [replay, Bool.and_eq_true, beq_iff_eq, Replay.accepts_iff] at ok
    obtain ⟨used, stop, out⟩ := ok
    have tr := (Replay.run_trace P last pc cells).2
    rw [used, Nat.sub_zero, stop, out] at tr
    simpa [outside] using tr
  | cons d ds ih =>
    simp only [replay, Bool.and_eq_true, atCall_iff] at ok
    obtain ⟨⟨⟨⟨used, enter⟩, valid⟩, start⟩, rest⟩ := ok
    have first := (Replay.run_trace P (d.steps + extra) pc cells).2
    rw [used, Nat.sub_zero, enter, start] at first
    have middle := (hc d valid).trace site.placed
    have tailRun := ih _ _ rest
    rw [Replay.store_write, start] at tailRun
    change Trace P (some site.next) (afterCall I d) _ _ _ at tailRun
    have tr := (first.append middle).append tailRun
    simp only [outside, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at tr ⊢
    convert tr using 1
    omega

theorem check_trace (site : Site P pairedInterpolation) (I : Input) (y : List Bool)
    (extra last : ℕ) (ds : List Cut) {cost : Cut → ℕ} (hc : Clock I cost)
    (ok : check site I y extra last ds = true) :
    Trace P (some .header) (slots (encodeInput I) [] [] []) none (slots [] [] [] y)
      (outside last ds + (ds.map cost).sum + ds.length * extra) := by
  have tr := replay_trace site I y extra last ds _ _ hc
    (show replay site I y extra last ds (some .header)
      (Replay.initial Private (encodeInput I)) = true from ok)
  rwa [Replay.initial_eq] at tr

end HasseCounting.Stack.SampleSweep.Segment
