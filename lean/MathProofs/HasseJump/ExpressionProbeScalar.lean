import MathProofs.HasseJump.ExpressionProbeExtract

/-! # A single polynomial scalar routine suffices for both readings -/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Exterior
open Frontier.Transfer (pts_member)
open Cuts.Numeric (takeOut)

variable {M : CostModel} {f : Value}

theorem pts_prefixRank (cost : PTS M f) : PTS M (prefixRank f) := by
  have names : PTS M fun q : Mask => List.range q.1.code.N :=
    PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)
  exact (pts_masked.pair (names.pair PTS.snd.fst')).comp cost

theorem pts_indices (cost : PTS M f) : PTS M (indices f) := by
  let Q := Poset × List ℕ
  have names : PTS M fun q : Q => List.range q.1.code.N :=
    PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)
  have arg : PTS M fun z : Q × ℕ => z.1.1 := PTS.fst.fst'
  have side : PTS M fun z : Q × ℕ => z.1.2 := PTS.fst.snd'
  have x : PTS M fun z : Q × ℕ => z.2 := PTS.snd
  have lo := (arg.pair (side.pair x)).comp (pts_prefixRank cost)
  have hi := (arg.pair (side.pair (x.add (PTS.const 1)))).comp (pts_prefixRank cost)
  exact PTS.filter₂ (P := fun (q : Q) i => !decide (i ∈ q.2) &&
    decide (prefixRank f (q.1,q.2,i) < prefixRank f (q.1,q.2,i+1))) names
    ((pts_member side x).not'.and' (PTS.lt' lo hi))

theorem pts_bases (cost : PTS M f) : PTS M (bases f) := by
  have names : PTS M fun q : Poset × List ℕ => List.range q.1.code.N :=
    PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)
  have other := pts_takeOut names PTS.snd
  exact (pts_indices cost).pair ((PTS.fst.pair other).comp (pts_indices cost))

theorem scalar (h : Values f) (cost : PTS M f) :
    (∀ d, Tapes M d (fun _ => True) (budget d)) ∧ Reports M (fun _ => True) :=
  via_values h (extracts h) cost (pts_bases cost)

end HasseJump.Clique.Search.Probe.Numeric
