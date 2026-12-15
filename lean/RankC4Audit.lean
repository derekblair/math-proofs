import Lean.Util.CollectAxioms
import MathProofs.RankC4

#check RankC4.headline
#check RankC4.simple_headline
#print RankC4.Reports
#print RankC4.Cost

#print axioms RankC4.hist_eq
#print axioms RankC4.collision
#print axioms RankC4.scaled
#print axioms RankC4.corr_eq
#print axioms RankC4.Frame.passes_iff
#print axioms RankC4.Frame.pivot_spec
#print axioms RankC4.Frame.drop
#print axioms RankC4.recovered
#print axioms RankC4.dimension
#print axioms RankC4.tight
#print axioms RankC4.fallback_iff
#print axioms RankC4.direct_bound
#print axioms RankC4.score_eq
#print axioms RankC4.Frame.diff
#print axioms RankC4.Frame.counts_eq
#print axioms RankC4.load_sum
#print axioms RankC4.located
#print axioms RankC4.totals_eq
#print axioms RankC4.correct
#print axioms RankC4.projects
#print axioms RankC4.double_cover
#print axioms RankC4.undirected_correct
#print axioms RankC4.histogram_work
#print axioms RankC4.fast
#print axioms RankC4.Fits.dividend
#print axioms RankC4.arithmetic_bound
#print axioms RankC4.address_bound
#print axioms RankC4.word_fits
#print axioms RankC4.headline
#print axioms RankC4.simple_headline

open Lean

/-- Check imported family declarations, including private and generated names. -/
def auditRankC4 : CoreM Unit := do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : Nat := 0
  let mut used : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.RankC4).isPrefixOf name then
      modules := modules + 1
      for n in data.constNames do
        if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do throwError "{n} in {name} uses {ax}"
          unless used.contains ax do used := ax :: used
        checked := checked + 1
      IO.println s!"{name} {data.constNames.size}"
  if modules != 15 || checked == 0 then throwError "Unexpected scope {modules} / {checked}"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.length} {used} NONSTANDARD=0"

#eval auditRankC4
