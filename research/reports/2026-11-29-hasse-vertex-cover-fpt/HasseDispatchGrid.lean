import HasseDispatchExit
import HasseDispatchRun

/-! Start at the exit of the grid. The compiled invocation supplies
the placement of the division, the cleanup and the width builder. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Reg Probes Replay Replay.Actions
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def block (q : Flow Reg) := Flow.seq clean (.seq prepare (stage q))

def whole (q : Flow Reg) : Site (asRoutine (block q)).prog (block q) where
  addr := Sum.inl
  next := .inr ()
  read := Sum.elim some (fun _ => none)
  read_eq := by intro i x; cases i <;> simp
  placed _ := rfl

def gridFile (xs : List ℕ) := loaded (context xs) 49 (fun _ => true)

private theorem build (q : Flow Reg) (xs : List ℕ) :
    Trace (asRoutine (block q)).prog (some (whole q).beginAt) (gridFile xs)
      (some (whole q).right.right.beginAt) (maskInput xs pad)
      (prepareTicks 0 0 + cleanCost 0 0) := by
  have left := (clean_runs (context xs) 49 (fun _ => true)).trace (whole q).left.placed
  have right := (prepare_exact (context xs) 49 (fun _ => true)).trace (whole q).right.left.placed
  rw [show Reader.pairWidth (context xs).h (context xs).n = pad+1 from
    (show Reader.pairWidth 0 0 = pad+1 by decide +kernel)] at right
  exact left.append right

variable {L : Type} {P : Program Bus L} {q : Flow Reg}

abbrev Mount (P : Program Bus L) (q : Flow Reg) :=
  Site P (SampleSweep.mounted prepare (branch q))

private theorem relabel {K J S T : Type} (c : Code K S) (ρ : K → J) (f : S → T) :
    (c.mount ρ id).mount (fun k => k) f = c.mount ρ f := by
  induction c with
  | jump | halt => rfl
  | put k b c ih => exact congrArg (Code.put (ρ k) b) ih
  | take k h ih => exact congrArg (Code.take (ρ k)) (funext ih)

def label (site : Mount P q) (x : (block q).Lbl) := site.addr (.inl x)
def nested (site : Mount P q) (x : (stage q).Lbl) := label site (.inr (.inr x))

theorem placed (site : Mount P q) :
    Mounted P wire (asRoutine (block q)) (label site) (fun _ => site.next) := by
  intro x
  exact (site.placed (.inl x)).trans
    (relabel (asRoutine (block q) x) wire.map (Sum.elim (label site) (fun _ => site.next)))

private theorem rename_twice {K J S T U : Type} (c : Code K S) (ρ : K → J)
    (f : S → T) (g : T → U) :
    (c.mount (fun k => k) f).mount ρ g = c.mount ρ (g ∘ f) := by
  induction c with
  | jump | halt => rfl
  | put k b c ih => exact congrArg (Code.put (ρ k) b) ih
  | take k h ih => exact congrArg (Code.take (ρ k)) (funext ih)

theorem inside (site : Mount P q) :
    Mounted P wire (asRoutine (stage q)) (nested site) (fun _ => site.next) := by
  intro x
  let f : (stage q).Lbl ⊕ Unit → (block q).Lbl ⊕ Unit :=
    Sum.elim (fun y => .inl (.inr (.inr y))) Sum.inr
  let g := Sum.elim (label site) (fun _ : Unit => site.next)
  have hg : g ∘ f = Sum.elim (nested site) (fun _ => site.next) := by
    funext y
    cases y <;> rfl
  have hc : (asRoutine (stage q) x).mount (fun k => k) f =
      asRoutine (block q) (.inr (.inr x)) :=
    (stage q).map_code Sum.inl (.inr ()) f x
  refine (placed site (.inr (.inr x))).trans ?_
  rw [← hc,rename_twice]
  exact congrArg (fun a => (asRoutine (stage q) x).mount wire.map a) hg

theorem mask_clock : (prepareTicks 0 0 + cleanCost 0 0) + 758210 = 10774805354764982 := by
  decide +kernel

variable {initial : Option L} {s t : Store Bus}

theorem reach (site : Mount P q) (xs : List ℕ) (B : Store Bus)
    (grid : Trace P initial s (some site.beginAt) (wire.embed B (gridFile xs)) 758210) :
    Trace P initial s
      (some (Sum.elim (nested site) (fun _ => site.next) (localSite q).beginAt))
      (wire.embed B (maskInput xs pad)) 10774805354764982 := by
  have a := trace_mount_aux (placed site) B (build q xs) rfl
  rw [← mask_clock]
  exact grid.append a

def tableClock := 1063773052897491358313679454236471

theorem table_clock : exitTicks pad + (callTicks width + arrival width 48) = tableClock := by
  decide +kernel

/-- No trace from the reconstruction is needed for this endpoint. -/
theorem delivered (site : Mount P q) (xs : List ℕ) (B : Store Bus)
    (grid : Trace P initial s (some site.beginAt) (wire.embed B (gridFile xs)) 758210) :
    Trace P initial s (some site.next) (wire.embed B (table xs pad)) tableClock := by
  let c := caller (inside site) xs pad B (reach site xs B grid)
  rw [← table_clock]
  exact (c.returned (by decide) 48 (by decide)).append
    (close (inside site) xs B (reach site xs B grid))

/-- The hypotheses concern only the grid output and the continuation
after the common denominator. The 49 calls all use the same placement. -/
theorem through_halt (site : Mount P q) (xs : List ℕ) (B : Store Bus) {v : Cells Bus}
    (grid : Trace P initial (store v) (some site.beginAt) (wire.embed B (gridFile xs)) 758210)
    (tail : Trace P (some site.next) (wire.embed B (table xs pad)) none t reconstructionTicks) :
    let c := caller (inside site) xs pad B (reach site xs B grid)
    ∃ es, Linked P (cfg initial (store v)) es (cfg none t) ∧ es.length = haltClock ∧
      ∀ p < 196, ∀ j < hi p-lo p,
        es[lo p+j]? = some (c.point p j,c.point p (j+1)) ∧
        (es.map (edgeStamp P))[lo p+j]? = some 793 := by
  have rest := leave (inside site) xs B (reach site xs B grid) tail
  let c := caller (inside site) xs pad B (reach site xs B grid)
  exact ⟨transcript P initial v ⟨haltClock,t,(c.halt rest).1⟩,c.continuous rest⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
