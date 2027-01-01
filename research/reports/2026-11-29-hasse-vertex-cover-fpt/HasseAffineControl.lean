import HasseAffineLog
import HasseInterpolationSite

/-! Recognize loop returns in the width builder, sample sweep and
reconstruction, including the nested calls to the two-slot solver.
Other addresses still execute in the same program, one at a time. -/
namespace HasseCounting.Stack
namespace Routines
deriving instance DecidableEq for RippleState
deriving instance DecidableEq for MulState
deriving instance DecidableEq for MulPhase
deriving instance DecidableEq for DivState
deriving instance DecidableEq for DivPhase
end Routines

namespace Replay.Batch.MatchPC

variable {A B K L : Type}

def skip : MatchPC A := ⟨fun _ _ => false, by intros; contradiction⟩

def known (A : Type) [DecidableEq A] : MatchPC A :=
  ⟨fun a b => decide (a = b), fun h => of_decide_eq_true h⟩

def join (p : MatchPC A) (q : MatchPC B) : MatchPC (A ⊕ B) where
  same
    | .inl x, .inl y => p.same x y
    | .inr x, .inr y => q.same x y
    | _, _ => false
  sound := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (p.sound h)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (q.sound h)

def inside {P : Program K L} {p : Flow K} (site : Site P p) (cmp : MatchPC p.Lbl) :
    MatchPC L where
  same a b :=
    match site.read a, site.read b with
    | some x, some y => cmp.same x y
    | _, _ => false
  sound := by
    intro a b h
    cases ha : site.read a with
    | none => simp [ha] at h
    | some x =>
      cases hb : site.read b with
      | none => simp [ha,hb] at h
      | some y =>
        simp only [ha,hb] at h
        rw [(site.read_eq _ _).mp ha, (site.read_eq _ _).mp hb, cmp.sound h]

/-- Structural loops without routine calls. -/
def basic : (p : Flow K) → MatchPC p.Lbl
  | .nop => skip
  | .step _ => known Unit
  | .seq p q => join (basic p) (basic q)
  | .test _ p q => join (known Unit) (join (basic p) (basic q))
  | .loop _ p => join (known Unit) (basic p)
  | @Flow.call _ _S _E _ _ _ _ _ => skip

end Replay.Batch.MatchPC

namespace SampleSweep.Segment
open Replay.Batch Routines
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

-- All routine calls handled here have a trivial continuation.
-- Their second summand is a dependent pair with empty payload.
private def exitPC {E : Type} {F : E → Type} : MatchPC (Σ e, F e) := .skip

local macro "plain_labels" : tactic =>
  `(tactic| repeat' first
    | apply MatchPC.join
    | exact MatchPC.known Unit
    | exact (MatchPC.skip : MatchPC Empty)
    | exact MatchPC.known RippleState
    | exact MatchPC.known MulPhase
    | exact MatchPC.known DivPhase
    | exact MatchPC.known Records.Phase
    | exact exitPC)

private def assemblePC : MatchPC PointEval.Two.assemble.Lbl := by plain_labels

private def samplePC : MatchPC pairedSample.Lbl :=
  let solve : MatchPC emptySolve.Lbl := .join (.join assemblePC .skip)
    (.join (.join (.known DivPhase) .skip) (.basic (Arith.moveWord Reg.c Reg.total Reg.tmp)))
  .join (.known Unit) (.join solve .skip)

private def sweepPC : MatchPC pairedSweep.Lbl := by
  unfold pairedSweep fromMask evaluate sweep emit
  -- Reader and transfer loops are small at zero labels.
  refine MatchPC.join .skip (.join .skip (.join (.join (.known Unit)
    (.join .skip (.join ?_ (.join samplePC ?_)))) ?_))
  all_goals plain_labels

private def buildPC : MatchPC (mounted prepare pairedSample).Lbl :=
  .join (.join .skip (.join (.join .skip (.basic finishWidth)) sweepPC)) .skip

private def setupPC : MatchPC (Lagrange.Lag.setup lag).Lbl := .basic (Lagrange.Lag.setup lag)
private def innerPC : MatchPC (Lagrange.Lag.inner lag).Lbl := by plain_labels
private def termPC : MatchPC (Lagrange.Lag.addTerm lag).Lbl := by plain_labels
private def finishPC : MatchPC (Lagrange.Lag.finish lag (.work .wd) (.work .out)).Lbl := by
  plain_labels

private def outerPC : MatchPC (Lagrange.Lag.outer lag).Lbl := by
  refine MatchPC.join (.join (.known Unit) (.join ?_ (.join ?_ (.join innerPC termPC)))) ?_
  all_goals plain_labels

def pairedMatch : MatchPC (Label pairedBody.Lbl) :=
  .inside pairedSite (.join .skip (.join buildPC (.join setupPC (.join outerPC finishPC))))

end SampleSweep.Segment
end HasseCounting.Stack
