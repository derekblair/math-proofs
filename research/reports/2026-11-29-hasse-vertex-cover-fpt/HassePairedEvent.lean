import HassePairedLog
import HasseSiteFrame
import HasseSiteProjection

/-! Retain the complete transition outside interpolation. Inside it
read the source address and both copies of the caller's parked stacks.
The observer has no clock, order index or expected output argument. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

inductive Phase
  | grid | production | reconstruction
  deriving DecidableEq

/-- The size port is working storage. The matrix, public value and output,
order registers, subtotal and spare are outside all three subflows. -/
def activePort : Bus → Bool
  | .size | .work (.reg _) | .work (.grid _) | .work (.lag _) | .work .wd | .work .out => true
  | _ => false

def caller (s : Store Bus) : Store Bus := fun k => if activePort k then [] else s k

inductive Event
  | direct (edge : PairedEdge)
  | inside (phase : Phase) (src dst : Store Bus)

def phaseOf : pairedInterpolation.Lbl → Phase
  | .inl _ => .grid
  | .inr (.inl _) => .production
  | .inr (.inr _) => .reconstruction

def eventAt (e : PairedEdge) : Option pairedInterpolation.Lbl → Event
  | none => .direct e
  | some x => .inside (phaseOf x) (caller e.1.stk) (caller e.2.stk)

def observeEdge (e : PairedEdge) : Event := eventAt e (e.1.l.bind pairedSite.read)

def constantEvent (phase : Phase) (s : Store Bus) := Event.inside phase s s

/-- Check support in the finite grid and Lagrange programs. For the
large recursive solver use the outer wiring alone, including every
internal address of the mounted routine. -/
private theorem grid_active : (Layout.gridOf layout).onStacks activePort = true := by
  rfl

private theorem reconstruction_active : reconstruct.onStacks activePort = true := by
  rfl

theorem interpolation_avoids {k : Bus} (off : activePort k = false) :
    pairedInterpolation.Avoids k := by
  have away (u : Reg) : wire.map u ≠ k := by
    intro eq
    have live : activePort (wire.map u) = true := by cases u <;> rfl
    rw [← eq, live] at off
    contradiction
  have mid : (mounted prepare pairedSample).Avoids k :=
    Flow.avoids_call (r := asRoutine (.seq clean (.seq prepare pairedSweep)))
      (κ := wire.map) away (Sum.inl (Sum.inl (Sum.inl ()))) (k := fun _ => .nop)
        (fun _ => True.intro)
  exact ⟨Flow.avoids_of_onStacks off _ grid_active, mid,
    Flow.avoids_of_onStacks off _ reconstruction_active⟩

theorem preserve_caller {p : Flow Bus} (site : Site pairedCode p)
    (avoid : ∀ k, activePort k = false → p.Avoids k) (x : p.Lbl) (s : Store Bus) :
    caller (execute (pairedCode (site.addr x)) s).2 = caller s := by
  funext k
  cases h : activePort k with
  | true => simp only [caller, h, ite_true]
  | false => simp [caller, h, site.preserves (avoid k h) x s]

end HasseCounting.Stack.SampleSweep.Segment
