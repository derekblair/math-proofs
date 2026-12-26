import URMStreamCount
import URMDraw
import URMDecorate
import URMEndpoints
import URMCensus
import URMLinks
import URMBridgeQuery
import URMCompiler
import URMActive
import URMAccept
import URMFinite
import URMSentence
import URMGraph
import URMRecords
import URMHistogram
import URMEvaluator
import URMTransitions
import URMRestriction
import URMBridgeVerifier
import URMCliquePorts
import URMExpressionWeights
import URMHubThreshold
import URMPortEncoding
import URMWeightedSelector

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name.toString.startsWith "URM" || name.toString.startsWith "MathProofs.URMTreewidth." then
      mods := mods + 1
      let before := thms
      for n in data.constNames do
        decls := decls + 1
        if (← getConstInfo n).isTheorem then thms := thms + 1
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n}"
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 31 || decls == 0 then throwError "Expected 31 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
