import HasseFlowSite
import HasseInterpolationReplay

/-! The interpolation call sites in the two production controllers.
Follow the tree used by Flow.code. Both paths return to the original
factorial loop, including when more orders remain to be tried. -/
namespace HasseCounting.Stack.SampleSweep
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- The complete consumer, including weighting and accumulation. -/
def roundSite (p : Flow Bus) :
    Site (framed (controllerEntry p) (controllerWith p).body) (roundWith p) :=
  let root := Site.body (controllerWith p) (controllerEntry p)
  let sweep := root.right.left.right.left
  let ordered := sweep.loopBody.left
  let valid := ordered.right.left.yes
  valid.right.left

/-- The free stage in controllerWith, inside the successful order test. -/
def controllerSite (p : Flow Bus) :
    Site (framed (controllerEntry p) (controllerWith p).body) p :=
  (roundSite p).left.left

def pairedSite : Site pairedCode pairedInterpolation :=
  controllerSite pairedInterpolation

/-- Include the two tests and the whole comparison in ordinary replay.
Only the negative branch of the full-core test reaches this site. -/
def adaptiveSite : Site adaptiveCode pairedInterpolation :=
  (controllerSite adaptiveInterpolation).no.right.no

variable {L : Type} {P : Program Bus L}

/-- The first instruction is the loop test in the first copy of
the core length for the type count. -/
def atInterpolation (site : Site P pairedInterpolation) (pc : Option L) : Bool :=
  site.left.left.left.left.left.atTest pc

theorem atInterpolation_eq (site : Site P pairedInterpolation) (pc : Option L) :
    atInterpolation site pc = true ↔ pc = some (pairedInterpolation.entry site.addr site.next) :=
  Site.atTest_eq site.left.left.left.left.left pc

end HasseCounting.Stack.SampleSweep
