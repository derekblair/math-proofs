import HasseDispatchLocal

/-! The empty input cannot take the nonempty-core branch. Keep that
subtree arbitrary while fixing every surrounding instruction, including
the header, order sweep, interpolation, weighting and readout. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Reg Probes
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-- The only live stacks on entry to interpolation are the census
of the one empty type, the accumulator and the output word width. -/
def seed : Store Bus
  | .work (.reg .counts) => ulist [0]
  | .work .acc => enc 2 0
  | .work .wd => unary 2
  | _ => []

def interp (q : Flow Reg) : Flow Bus :=
  .seq (Layout.gridOf layout) (.seq (SampleSweep.mounted prepare (branch q))
    (Lagrange.lagrangeFlow lag (.work .wd) (.work .out)))

/-- The controller of HassePairedController with only the code after
a failed empty-core test left as a parameter. -/
def body (q : Flow Reg) : Flow Bus :=
  let pre := Flow.seq (Points.interpWidthFlow loop layout (.work .wd))
    (Arith.zeroWord (.work .wd) (.work .spare) (.work .acc))
  let weight := Arith.factorialsFlow unit (loop .census) (slot z) (.work .wd)
    (slot tmp) (slot aux) (slot save) (slot one) (slot point) (.work .out)
    (slot base) (slot Reg.total)
  let add := Cons.addToFlow unit (.work .out) (.work .acc) (slot tmp)
  Ctrl.bodyOf loop (.work .acc) pre (.seq (.seq (interp q) weight) add) (dropAll (.work .wd))

def first (q : Flow Reg) : (body q).Lbl :=
  .inl (.inl (.inl (.inl (.inl ()))))

def program (q : Flow Reg) : Program Bus (Label (body q).Lbl) :=
  framed (first q) (body q).body

/-- Descend through the order loop, its successful test and its census.
The continuation is the first instruction of factorial weighting. -/
def call (q : Flow Reg) : Site (program q) (interp q) :=
  let root := Site.body (body q) (first q)
  let trial := root.right.left.right.left.loopBody.left
  trial.right.left.yes.right.left.left.left

def evaluation (q : Flow Reg) : Mount (program q) q := (call q).right.left

theorem entry_eq (q : Flow Reg) :
    (call q).left.next = (evaluation q).beginAt := rfl

theorem return_eq (q : Flow Reg) :
    (evaluation q).next = (call q).right.right.beginAt := rfl

theorem evaluation_trace (q : Flow Reg) :
    Trace (program q) (some (call q).left.next) (wire.embed seed (gridFile [0]))
      (some (call q).right.right.beginAt) (wire.embed seed (table [0] pad))
      (tableClock-758210) :=
  local_table (evaluation q) [0] seed

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
