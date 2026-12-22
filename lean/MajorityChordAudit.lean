import MathProofs.MajorityChord
import Lean

/-! Check the public results by name and the complete compiled family by module. -/

#print axioms MajorityChord.Inc.symm
#print axioms MajorityChord.Listing.ne
#print axioms MajorityChord.Listing.atIndex
#print axioms MajorityChord.mem_extensions
#print axioms MajorityChord.Majority.minority_eq
#print axioms MajorityChord.minority_comm
#print axioms MajorityChord.votes_add
#print axioms MajorityChord.votes_zero
#print axioms MajorityChord.Majority.no_reverse
#print axioms MajorityChord.Majority.respects

#print axioms MajorityChord.generate_nodup
#print axioms MajorityChord.legal_cons
#print axioms MajorityChord.mem_generate
#print axioms MajorityChord.extensions_eq
#print axioms MajorityChord.size_eq
#print axioms MajorityChord.filter_count
#print axioms MajorityChord.votes_eq
#print axioms MajorityChord.finListing

#print axioms MajorityChord.exchange_twice
#print axioms MajorityChord.exchange_idx
#print axioms MajorityChord.Listing.exchange
#print axioms MajorityChord.Blocked.backward
#print axioms MajorityChord.Blocked.witness
#print axioms MajorityChord.Critical.unblocked
#print axioms MajorityChord.exchange_iff
#print axioms MajorityChord.loss_le
#print axioms MajorityChord.Critical.defect_zero
#print axioms MajorityChord.sum_exchange
#print axioms MajorityChord.exchange_bound
#print axioms MajorityChord.chord_bound
#print axioms MajorityChord.critical_shorter

#print axioms MajorityChord.shortest_exists
#print axioms MajorityChord.Majority.best
#print axioms MajorityChord.Shortest.local_lt
#print axioms MajorityChord.Shortest.antichain
#print axioms MajorityChord.Shortest.obstruction
#print axioms MajorityChord.Shortest.middle_chain
#print axioms MajorityChord.adjacent_of_guard
#print axioms MajorityChord.width_two
#print axioms MajorityChord.halve
#print axioms MajorityChord.logarithmic_bound

#print axioms MajorityChord.generate_nonempty
#print axioms MajorityChord.total_pos
#print axioms MajorityChord.share_le
#print axioms MajorityChord.complementary
#print axioms MajorityChord.exchange_probability
#print axioms MajorityChord.adjacent_iff

#print axioms MajorityChord.adjacent_transfer
#print axioms MajorityChord.AutonomousThree.reorder
#print axioms MajorityChord.AutonomousThree.swap_ab
#print axioms MajorityChord.AutonomousThree.swap_bc
#print axioms MajorityChord.AutonomousThree.thirds
#print axioms MajorityChord.AutonomousThree.gap
#print axioms MajorityChord.AutonomousThree.adjacent_third

#print axioms MajorityChord.Obstruction.global_max
#print axioms MajorityChord.Obstruction.not_adjacent_max
#print axioms MajorityChord.Obstruction.above_third
#print axioms MajorityChord.defect_eq
#print axioms MajorityChord.loss_eq

#print axioms MajorityChord.Six.strict
#print axioms MajorityChord.Six.width
#print axioms MajorityChord.Six.two_plus_two
#print axioms MajorityChord.Six.size
#print axioms MajorityChord.Six.majority
#print axioms MajorityChord.Six.guard
#print axioms MajorityChord.Six.adjacent_max

#print axioms MajorityChord.Nine.strict
#print axioms MajorityChord.Nine.width
#print axioms MajorityChord.Nine.size
#print axioms MajorityChord.Nine.counts
#print axioms MajorityChord.Nine.majority
#print axioms MajorityChord.Nine.adjacent_counts
#print axioms MajorityChord.Nine.swap_counts
#print axioms MajorityChord.Nine.witness
#print axioms MajorityChord.Nine.failure

#print axioms MajorityChord.Ten.strict
#print axioms MajorityChord.Ten.width
#print axioms MajorityChord.Ten.size
#print axioms MajorityChord.Ten.counts
#print axioms MajorityChord.Ten.majority
#print axioms MajorityChord.Ten.adjacent_counts
#print axioms MajorityChord.Ten.swap_counts
#print axioms MajorityChord.Ten.witness
#print axioms MajorityChord.Ten.failure

#print axioms MajorityChord.headline
#print axioms MajorityChord.Obstruction.exact_maxima
#print axioms MajorityChord.Nine.maxima
#print axioms MajorityChord.Ten.maxima

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut used : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.MajorityChord).isPrefixOf name then
      modules := modules + 1
      let mut count : Nat := 0
      for n in data.constNames do
        match env.find? n with
        | none => throwError "Missing declaration {n}"
        | some (.thmInfo _) => count := count + 1
        | some (.axiomInfo _) => throwError "Local axiom {n}"
        | _ => pure ()
        for ax in ← collectAxioms n do
          unless allowed.contains ax do throwError "{name} / {n} uses {ax}"
          unless used.contains ax do used := ax :: used
      IO.println s!"{name} declarations={data.constNames.size} theorems={count}"
      total := total + data.constNames.size
      thms := thms + count
  unless modules == 11 && thms > 0 do throwError "Wrong module scope"
  IO.println s!"MODULES={modules} DECLARATIONS={total} THEOREMS={thms}"
  IO.println s!"AXIOMS={used.length} {used} NONSTANDARD=0"
