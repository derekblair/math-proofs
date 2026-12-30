import MathProofs.HasseJump.CountingCompose
import MathProofs.HasseJump.CountingDepthCode

/-! # Recover the written charge after arbitrary intermediate codes

On the tree machine, a time-bounded transformation propagates a depth
bound even when the input code has no size bound. Begin at a written
query list and apply any fixed finite sequence of substitutions. Only
the last target needs the depth-to-size condition.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param
open HasseJump.Clique.Verifier.PacketDepth
open WordTable (product fixed)

variable {P : Problem} {T U : ParamProblem} {qs : P.base.I → List T.I}

def DepthTable (P : Problem) (T : ParamProblem) (qs : P.base.I → List T.I) : Prop :=
  CallTable treeModel P T qs ∧ FPTBound P.base (fun x => HasseJump.Clique.Verifier.PacketDepth.depth (enc (qs x)))

theorem WordTable.depths (r : WordTable treeModel P T qs) : DepthTable P T qs := by
  obtain ⟨f,d,h⟩ := r.2.1
  exact ⟨r.calls,f,d,fun x => (depth_le_size _).trans (h x)⟩

namespace DepthTable

theorem substitute (r : DepthTable P T qs) (R : TTReduction treeModel T U) :
    DepthTable P U (fun x => CallTable.expand R (qs x)) := by
  obtain ⟨t,run,time⟩ := r.1.expand_time R
  obtain ⟨p,c,exec⟩ := run
  have start := sum_time r.2 (fixed _ (literalBudget p))
  have extra := product (fixed _ c) (sum_time time (fixed _ 1))
  obtain ⟨f,d,h⟩ := sum_time start extra
  refine ⟨r.1.substitute R,f,d,fun x => le_trans ?_ (h x)⟩
  obtain ⟨_,eval,le⟩ := exec (qs x)
  have cap := eval_bound eval (HasseJump.Clique.Verifier.PacketDepth.depth (enc (qs x)) + literalBudget p)
    (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  exact cap.trans (Nat.add_le_add_left le _)

theorem written (r : DepthTable P T qs) (h : DepthCode T.I) :
    WordTable treeModel P T qs :=
  CallTable.written_iff.mpr ⟨r.1,CountingPosition.charge (B := P.base) qs h.list r.2⟩

end DepthTable

theorem WordTable.substitute_of_depth (r : WordTable treeModel P T qs)
    (R : TTReduction treeModel T U) (h : DepthCode U.I) :
    WordTable treeModel P U (fun x => ((qs x).map R.queries).flatten) :=
  (r.depths.substitute R).written h

end HasseJump.WeightedCNF
