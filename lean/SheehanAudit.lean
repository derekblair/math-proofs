import Lean.Util.CollectAxioms
import MathProofs.Sheehan
import Mathproofs.Combinatorics.SheehanOddGuardModule
import Mathproofs.Combinatorics.SheehanBothFixedMatchings
import Mathproofs.Combinatorics.SheehanFixtureConnectivity

/-! Standalone audit of the Sheehan modules, including private declarations. -/

#print axioms Sheehan.Multigraph.berman_even_spanningTree_decomps
#print axioms Sheehan.thomason_fourRegular_parity_headline
#print axioms Sheehan.sixCut_twoCycle_headline
#print axioms Sheehan.fourCut_unconditional_headline
#print axioms Sheehan.FourCut.fourCut_aligned_two_one_second_hamilton
#print axioms Sheehan.FourCut.fourCut_repeated_ports_two_one_second_hamilton
#print axioms Sheehan.eightCut_rectangles_pool_headline
#print axioms Sheehan.EightCutRectangles.oddShore_realization_second_hamilton
#print axioms Sheehan.EightCutParity.eightCut_to_parity_data
#print axioms Sheehan.EightCutParity.eightCut_to_parity_model
#print axioms Sheehan.EightCutCert.parityModel_to_canonical_orbit
#print axioms Sheehan.EightCutCert.origClause_sound
#print axioms Sheehan.EightCutCert.checkRange_sound
#print axioms Sheehan.EightCutParity.eightCutParityModel_isEmpty
#print axioms Sheehan.EightCutParity.eightCut_support_second_hamilton
#print axioms Sheehan.eightCut_support_headline
#print axioms Sheehan.EightCutShort.supported_split_forbidden
#print axioms Sheehan.eightCut_short_shore_headline
#print axioms Sheehan.eightCut_four_vertex_shore_headline
#print axioms Sheehan.weakDomination_exponential_headline
#print axioms Sheehan.WeakDomination.packing_lower
#print axioms Sheehan.WeakDomination.packing_upper
#print axioms Sheehan.WeakDomination.weakObsGraph_fourVertexConnected
#print axioms Sheehan.WeakDomination.connected_exp_weak_dom_obstructions
#print axioms SheehanOddGuardModule.no_nonempty_local_guard
#print axioms SheehanBothFixedMatchings.fixed_matchings_certificate
#print axioms SheehanBothFixedMatchings.alternate_certificate

#print axioms Sheehan.FourVertexConnected.of_routes
#print axioms SheehanBothFixedMatchings.fixture_fourRegular
#print axioms SheehanBothFixedMatchings.fixture_fourVertexConnected

open Lean

#eval show CoreM Unit from do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.Sheehan).isPrefixOf m ||
        m == `Mathproofs.Combinatorics.SheehanOddGuardModule ||
        m == `Mathproofs.Combinatorics.SheehanBothFixedMatchings ||
        m == `Mathproofs.Combinatorics.SheehanFixtureConnectivity then
      modules := modules + 1
      for n in data.constNames do
        let axioms ← collectAxioms n
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{n} in {m} relies on {ax}"
        checked := checked + 1
      IO.println s!"{m} {data.constNames.size}"
  if modules != 34 || checked == 0 then throwError "Unexpected audit scope of {modules} modules"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} NONSTANDARD=0"
