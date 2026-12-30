import HasseDispatchSetup

/-! Isolate the obligations outside the 49 signed divisions. A caller
executes the header, prepares two ones, and connects each actual return
to the next call. No trace or clock inside a division is a premise. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Routines
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- W includes the sign bit. The point indices run from 49 down to 1. -/
def preparation (W t : ℕ) := 65*W+86+(18*W+27)*t

def callTicks (W : ℕ) := 11*(W+1) + Div.ticks W W

/-- The mask reader and reversal follow the width builder. -/
def sweepStart := 10774805354764982 + (3*49+1+(2*1225+4*49)) + (2*1225+4*49+1)

/-- Three word transfers after the return, followed by the next preparation. -/
def outside (W k : ℕ) := 6*(W+1) + preparation W (48-k)

def arrival (W : ℕ) : ℕ → ℕ
  | 0 => sweepStart + preparation W 49
  | k+1 => outside W k + (callTicks W + arrival W k)

variable {K L : Type} [DecidableEq K] {P : Program K L}
  {w : ℕ} {initial : Option L} {s : Store K}

/-- The same registers and controller code at every call. Only the
unrelated stacks, represented by rest, may differ between calls. -/
structure Caller (P : Program K L) (w : ℕ) (initial : Option L) (s : Store K) where
  wire : Rename Alu K
  label : DivPhase → L
  next : Unit → L
  rest : ℕ → Store K
  site : Mounted P wire divPass label next
  head : Trace P initial s (some (label (.signA false))) (wire.embed (rest 0) (input w))
    (sweepStart + preparation (w+1) 49)
  between : ∀ k < 48, Trace P (some (next ())) (wire.embed (rest k) (output w))
    (some (label (.signA false))) (wire.embed (rest (k+1)) (input w)) (outside (w+1) k)

namespace Caller
variable (c : Caller P w initial s)

theorem signed (pos : 0 < w) (k : ℕ) (valid : k < 49) :
    Trace P initial s (some (c.label (.signA false))) (c.wire.embed (c.rest k) (input w))
      (arrival (w+1) k) := by
  induction k with
  | zero => exact c.head
  | succ k ih =>
    have call := Trace.mount c.site (c.rest k) (finish w pos)
    exact ((ih (by omega)).append call).append (c.between k (by omega))

theorem dispatch (pos : 0 < w) (k : ℕ) (valid : k < 49) :
    Trace P initial s (some (c.label (.run false false .start)))
      (c.wire.embed (c.rest k) (ready w 0)) (7*(w+2)+arrival (w+1) k) :=
  (c.signed pos k valid).append (trace_mount_aux c.site (c.rest k) (setup w pos) rfl)

theorem returned (pos : 0 < w) (k : ℕ) (valid : k < 49) :
    Trace P initial s (some (c.next ())) (c.wire.embed (c.rest k) (output w))
      (callTicks (w+1)+arrival (w+1) k) :=
  (c.signed pos k valid).append (Trace.mount c.site (c.rest k) (finish w pos))

end Caller
end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
