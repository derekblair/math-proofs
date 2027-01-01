import MathProofs.HasseJump.ExpressionProbeTableRows
import MathProofs.HasseJump.ExpressionProbeTableTime
import MathProofs.HasseJump.ExpressionProbeTableResult

/-! # Bounded discovery without a terminal rank oracle

The same machine computes a single permutation for the two readings.
Arbitrary tie choices occur only in its mathematical specification.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Exterior
open Profiles (width)

def minimum : Numeric.Value := value check

def service : Numeric.Service := Numeric.assemble minimum (Numeric.bases minimum)

def permutation (p : Poset) := (Numeric.final service p).2

variable {M : CostModel}

theorem minimum_spec : Numeric.Values minimum := values check_spec

theorem pts_minimum : PTS M minimum := pts_value pts_check

theorem threshold : Numeric.Decides (Numeric.atMost minimum) ∧ PT M (Numeric.atMost minimum) :=
  ⟨Numeric.atMost_spec minimum_spec,(PTS.fst.comp pts_minimum).le PTS.snd⟩

theorem service_spec : Numeric.Returns service :=
  Numeric.assemble_returns minimum_spec (Numeric.extracts minimum_spec)

theorem pts_service : PTS M service := by
  have h := Numeric.pts_reconstruct (pts_minimum (M := M))
  exact h.pair ((PTS.fst.pair h).comp (Numeric.pts_bases pts_minimum))

theorem implements : ∃ ask : Finder, Correct ask ∧ Numeric.Implements service ask := by
  have each (p : Poset) (T W : Finset (Fin p.code.N)) :
      ∃ a, W ⊆ T → Numeric.VerifiedCut p T W a ∧ service (input p T W) = Numeric.encode a := by
    by_cases sub : W ⊆ T
    · obtain ⟨a,cert,e⟩ := service_spec p T W sub
      exact ⟨a,fun _ => ⟨cert,e⟩⟩
    · exact ⟨⟨∅,∅,∅⟩,fun h => (sub h).elim⟩
  choose ask good using each
  refine ⟨ask,?_,fun p T W sub => (good p T W sub).2⟩
  intro p T W sub
  obtain ⟨cert,valid,price⟩ := (good p T W sub).1
  exact ⟨cert.1,valid,fun A e => price.trans ((cert.minimum A e).trans (rank_le_load _ A))⟩

theorem common (M : CostModel) :
    (∀ d, Fast M d (fun _ => True) permutation) ∧
    ∀ p, (permutation p).Perm (List.range p.code.N) ∧
      ∀ d, Supports d p (intervals p.code.N (permutation p)) (budget d (width false p)) := by
  obtain ⟨ask,ok,impl⟩ := implements
  have eq : permutation = order ask := by
    funext p
    rw [permutation,Numeric.final_eq ok impl]
  rw [eq]
  exact ⟨fun d => Numeric.fast_order ok impl pts_service d (fun _ => True),
    fun p => ⟨perm ok p,supports ok p⟩⟩

theorem discovery (M : CostModel) :
    (∀ d, Tapes M d (fun _ => True) (budget d)) ∧ Reports M (fun _ => True) :=
  Numeric.reduction service_spec pts_service

end HasseJump.Clique.Search.Probe.Table
