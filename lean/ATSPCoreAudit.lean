import Lean.Util.CollectAxioms
import MathProofs.ATSPCore

#check ATSPCore.tour_iff_reaches
#print ATSPCore.Network.represents
#print ATSPCore.Certified
#check ATSPCore.exact_relaxation
#check ATSPCore.certified_iff
#check ATSPCore.recognized_iff
#check ATSPCore.Network.failure
#check ATSPCore.Network.success
#check ATSPCore.search_size
#check ATSPCore.Word.correct
#check ATSPCore.Word.calls_bound
#print ATSPCore.branch
#check ATSPCore.branch_tilt
#check ATSPCore.plain747
#check ATSPCore.overlay94

#print axioms ATSPCore.Stable.sum
#print axioms ATSPCore.splice_stable
#print axioms ATSPCore.splice_decreases
#print axioms ATSPCore.splice
#print axioms ATSPCore.tour_iff_reaches
#print axioms ATSPCore.Tour.no_loop

#print axioms ATSPCore.shifts
#print axioms ATSPCore.Network.valid_swap
#print axioms ATSPCore.Network.total_swap
#print axioms ATSPCore.lift_tour
#print axioms ATSPCore.realize
#print axioms ATSPCore.exact_relaxation

#print axioms ATSPCore.Origin.unique
#print axioms ATSPCore.Origin.source
#print axioms ATSPCore.Tour.covered
#print axioms ATSPCore.crosses
#print axioms ATSPCore.small_witness
#print axioms ATSPCore.pinned_connected

#print axioms ATSPCore.node_bound
#print axioms ATSPCore.found
#print axioms ATSPCore.rejected

#print axioms ATSPCore.starts_mono
#print axioms ATSPCore.trace_spec
#print axioms ATSPCore.obstruct
#print axioms ATSPCore.clean_spec
#print axioms ATSPCore.search_size

#print axioms ATSPCore.Network.canonical_valid
#print axioms ATSPCore.Network.admits_iff
#print axioms ATSPCore.Network.recognition_spec
#print axioms ATSPCore.Network.failure
#print axioms ATSPCore.Network.success

#print axioms ATSPCore.starts_inside
#print axioms ATSPCore.count_direct
#print axioms ATSPCore.factor_exists
#print axioms ATSPCore.matching_rank
#print axioms ATSPCore.certified_iff
#print axioms ATSPCore.recognized_iff

#print axioms ATSPCore.Word.le_better
#print axioms ATSPCore.Word.le_combine
#print axioms ATSPCore.Word.le_best
#print axioms ATSPCore.Word.run_append
#print axioms ATSPCore.Word.order_length
#print axioms ATSPCore.Word.split

#print axioms ATSPCore.Word.single
#print axioms ATSPCore.Word.correct
#print axioms ATSPCore.Word.half
#print axioms ATSPCore.Word.calls_bound

#print axioms ATSPCore.choose_mono_left
#print axioms ATSPCore.binom_term
#print axioms ATSPCore.branch_tilt
#print axioms ATSPCore.plain
#print axioms ATSPCore.depth_one
#print axioms ATSPCore.last_tilt
#print axioms ATSPCore.proportion

#print axioms ATSPCore.plain90
#print axioms ATSPCore.plain75
#print axioms ATSPCore.plain747
#print axioms ATSPCore.overlay85
#print axioms ATSPCore.overlay94

open Lean

/-- Inspect all imported declarations of the library, including auxiliary names. -/
def auditATSPCore : CoreM Unit := do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.ATSPCore).isPrefixOf name then
      modules := modules + 1
      for n in data.constNames do
        if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do throwError "{n} in {name} uses {ax}"
          unless used.contains ax do used := ax :: used
        checked := checked + 1
      IO.println s!"{name} {data.constNames.size}"
  if modules != 12 || checked == 0 then throwError "Unexpected scope {modules} / {checked}"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.length} {used} NONSTANDARD=0"

#eval auditATSPCore
