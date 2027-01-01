import HasseOrderHistory
import HasseSegmentClock

/-! Build a common schedule backwards from halt. A run of ordinary
instructions increases the distance to the next cut, or to halt when
there are no cuts left. Only the two interpolation sites add a cut. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)} {site : Site P pairedInterpolation}
variable {I : Input} {y : List Bool} {extra last : ℕ} {ds : List Cut}
variable {i j : Option (Label L)} {s t : Store Bus}

/-- The checker may receive any sparse representation of the same store. -/
def Continues (site : Site P pairedInterpolation) (I : Input) (y : List Bool)
    (extra last : ℕ) (ds : List Cut) (i : Option (Label L)) (s : Store Bus) : Prop :=
  ∀ cells, Replay.store cells = s → replay site I y extra last ds i cells = true

def addSteps (n : ℕ) : List Cut → List Cut
  | [] => []
  | d :: rest => {d with steps := d.steps+n} :: rest

def addLast (n last : ℕ) : List Cut → ℕ
  | [] => last+n
  | _ :: _ => last

theorem Continues.prepend {n : ℕ} (tr : Trace P i s j t n)
    (ok : Continues site I y extra last ds j t) :
    Continues site I y extra (addLast n last ds) (addSteps n ds) i s := by
  intro cells h
  cases ds with
  | nil =>
    obtain ⟨v, store, eq⟩ := Replay.follow tr cells h last
    simpa only [addSteps, addLast, replay, eq] using ok v store
  | cons d ds =>
    obtain ⟨v, store, eq⟩ := Replay.follow tr cells h (d.steps+extra)
    rw [show d.steps+extra+n = d.steps+n+extra by omega] at eq
    simp only [addSteps, addLast, replay, eq, Bool.and_eq_true, atCall_iff]
    have tail := ok v store
    simp only [replay, Bool.and_eq_true, atCall_iff] at tail
    exact tail

/-- A proposed cut succeeds if the ordinary trace reaches precisely
the right entry store. The resumed store is forced by the checker. -/
theorem Continues.cut (d : Cut) (good : Valid I d)
    (tr : Trace P i s (some site.beginAt) (before I d) (d.steps+extra))
    (ok : Continues site I y extra last ds (some site.next) (afterCall I d)) :
    Continues site I y extra last (d :: ds) i s := by
  intro cells h
  obtain ⟨v, store, eq⟩ := Replay.follow tr cells h 0
  rw [Nat.zero_add, Replay.run] at eq
  simp only [replay, eq, Bool.and_eq_true, atCall_iff]
  refine ⟨⟨⟨⟨True.intro, rfl⟩, good⟩, store⟩, ok _ ?_⟩
  rw [Replay.store_write, store, afterCall]

/-- Record both the order of successful trials and the mathematical
partial sums. The latter need not be supplied to the program. -/
def Finishes (I : Input) (y : List Bool)
    (a : Option (Label pairedBody.Lbl)) (b : Option (Label adaptiveBody.Lbl))
    (s : Store Bus) (seen : List ℕ) : Prop :=
  ∃ (last : ℕ) (ds : List Cut), seen ++ ds.map Cut.index = Loop.indices I ∧
    ds.map Cut.acc = (ds.map Cut.index).map (Loop.subtotal I) ∧
    Continues pairedSite I y 0 last ds a s ∧
    Continues adaptiveSite I y (offset I) last ds b s

def history (I : Input) (y : List Bool) : History pairedCode adaptiveCode where
  holds := Finishes I y
  back := by
    intro i j k l s t n xs left right tail
    obtain ⟨last, ds, order, sums, a, b⟩ := tail
    refine ⟨addLast n last ds, addSteps n ds, ?_, ?_, a.prepend left, b.prepend right⟩
    · cases ds <;> exact order
    · cases ds <;> exact sums

theorem finished (I : Input) (y : List Bool) :
    (history I y).holds none none (slots [] [] [] y) (Loop.indices I) := by
  refine ⟨0, [], List.append_nil _, rfl, ?_, ?_⟩ <;>
    intro cells h <;>
    simp [replay, Replay.run, Replay.accepts_iff, h]

theorem Finishes.checks
    (done : Finishes I y (some .header) (some .header) (slots (encodeInput I) [] [] []) []) :
    ∃ (last : ℕ) (ds : List Cut), ds.map Cut.index = Loop.indices I ∧
      ds.map Cut.acc = (Loop.indices I).map (Loop.subtotal I) ∧ both I y last ds = true := by
  obtain ⟨last, ds, order, sums, a, b⟩ := done
  rw [List.nil_append] at order
  rw [order] at sums
  refine ⟨last, ds, order, sums, ?_⟩
  simp only [both, Bool.and_eq_true]
  exact ⟨a (Replay.initial Private (encodeInput I)) (Replay.initial_eq _),
    b (Replay.initial Private (encodeInput I)) (Replay.initial_eq _)⟩

end HasseCounting.Stack.SampleSweep.Segment
