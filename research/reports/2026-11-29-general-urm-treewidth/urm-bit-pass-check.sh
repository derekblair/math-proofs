#!/usr/bin/env bash
# Check just the Init-based additions. Use the installed toolchain of lean/lean-toolchain.
# Arguments are the toolchain directory and a NEW absolute private output directory.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
toolchain=${1:?installed Lean toolchain directory}
out=${2:?new private output directory}
[[ $toolchain = /* && $out = /* && -x $toolchain/bin/lean ]]
mkdir "$out"
export LEAN_PATH="$out" LEAN_SYSROOT="$toolchain"
modules=(
    URMPostorderBitRun URMPostorderPacketHead URMPostorderPacketTime
    URMPostorderTrialClock URMPostorderTrialOrder URMPostorderTrialGrid
    URMPostorderTrialService URMPostorderTrialPass URMPostorderPacketPass
    URMPostorderSeparator URMPostorderFlow URMPostorderVertexCut URMPostorderFlowWork
    URMPostorderTerminalSplit URMPostorderTerminalSearch URMPostorderColor URMPostorderComponents
    URMPostorderBagRegion URMPostorderBagCut URMPostorderBagChildren URMPostorderBagShape
    URMPostorderBagBuild URMPostorderBagSearch URMPostorderOrdinary URMPostorderGrouping
    URMPostorderTrialFields URMPostorderTrialDispatch URMPostorderTrialEdge
    URMPostorderTrialLookup URMPostorderTrialReuse
    URMPostorderGraphColumns
    URMPostorderGraphReader
    URMPostorderGraphSetup
    URMPostorderGraphInput
    URMPostorderGraphProbe
    URMPostorderGraphAdjacency
    URMPostorderGraphSlots
    URMPostorderGraphNice
    URMPostorderGraphNumber
    URMPostorderGraphPlan
    URMPostorderGraphScript
    URMPostorderGraphCollect
    URMPostorderGraphMachine
    URMPostorderTrialRow
    URMPostorderTrialFacts
    URMPostorderTrialAction
    URMPostorderGraphCount
    URMPostorderGraphWidth
    URMPostorderGraphHalve
    URMPostorderGraphTape
    URMPostorderGraphRelease
    URMPostorderGraphSerial
    URMPostorderGraphClocks
    URMPostorderGraphLaunch
    URMPostorderTrialBranches
    URMPostorderGraphDictionary
    URMPostorderGraphQuery
    URMPostorderGraphCursor
    URMPostorderGraphSweep
    URMPostorderGraphMatrix
    URMPostorderGraphLinks
    URMPostorderGraphCopies
    URMPostorderGraphTerminals
    URMPostorderGraphLimits
    URMPostorderGraphSurvivors
    URMPostorderGraphBridges
    URMPostorderGraphRecover
    URMPostorderGraphPort
    URMPostorderGraphResidual
    URMPostorderGraphFrontier
    URMPostorderGraphHistory
    URMPostorderGraphAugment
    URMPostorderGraphCut
    URMPostorderGraphReply
    URMPostorderGraphAllowances
    URMPostorderGraphClient
    URMPostorderGraphSpace
    URMPostorderGraphAnswer
    URMPostorderGraphExchange
    URMPostorderGraphWeave
    URMPostorderGraphCapacity
    URMPostorderGraphPreparation
    URMPostorderGraphScratch
    URMPostorderGraphAttempt
    URMPostorderGraphSchedule
    URMPostorderGraphReset
    URMPostorderGraphSeparate
    URMPostorderGraphPairing
    URMPostorderGraphSimple
    URMPostorderGraphLabels
    URMPostorderGraphSupport
    URMPostorderGraphIndex
    URMPostorderGraphFirst
    URMPostorderGraphScatter
    URMPostorderGraphSpool
    URMPostorderGraphFan
    URMPostorderGraphChildren
    URMPostorderGraphExpand
    URMPostorderGraphFrame
    URMPostorderGraphAgenda
    URMPostorderGraphTraversal
    URMPostorderGraphDescent
    URMPostorderGraphGrow
    URMPostorderGraphGuess
    URMPostorderGraphRepeat
    URMPostorderGraphPlanner
    URMPostorderGraphUnpack
    URMPostorderGraphRestore
    URMPostorderGraphMask
    URMPostorderGraphCensus
    URMPostorderGraphCoverage
    URMPostorderGraphClaim
    URMPostorderGraphOwners
    URMPostorderGraphGroups
    URMPostorderGraphVolume
    URMPostorderGraphAllocate
    URMPostorderGraphRun
    URMPostorderGraphVacant
    URMPostorderGraphReslot
    URMPostorderTrialSwitch
    URMPostorderTrialCursor
    URMPostorderTrialClose
    URMPostorderGraphTrim
    URMPostorderGraphChain
    URMPostorderGraphPrune
    URMPostorderGraphAddresses
    URMPostorderGraphResume
    URMPostorderGraphTrimmed
    URMPostorderGraphAllot
    URMPostorderGraphOccupy
    URMPostorderGraphDress
    URMPostorderGraphWrite
    URMPostorderGraphEdits
    URMPostorderGraphHandoff
    URMPostorderGraphService
    URMPostorderGraphPipeline
    URMPostorderGraphCommit
    URMPostorderGraphSlice
    URMPostorderGraphDirectory
    URMPostorderGraphFringe
    URMPostorderGraphPick
    URMPostorderGraphGathered
    URMPostorderGraphRouteFields
    URMPostorderGraphFringeWalk
    URMPostorderGraphLedger
    URMPostorderGraphTeller
    URMPostorderGraphDispatch
    URMPostorderGraphOffers
    URMPostorderGraphSession
    URMPostorderGraphReadout
    URMPostorderGraphCompetition
    URMPostorderGraphRespond
    URMPostorderGraphLabelFile
    URMPostorderGraphRouted
    URMPostorderGraphAttend
    URMPostorderGraphAttended
    URMPostorderGraphCounters
    URMPostorderGraphIntegrated
    URMPostorderGraphTyped
    URMPostorderGraphRefine
    URMPostorderGraphRuler
    URMPostorderGraphMeters
    URMPostorderGraphZeroProbe
    URMPostorderGraphPacketReply
    URMPostorderGraphOrdinal
    URMPostorderGraphTicket
    URMPostorderGraphIssue
    URMPostorderGraphOpcode
    URMPostorderGraphSplice
    URMPostorderGraphSelector
    URMPostorderGraphJunction
    URMPostorderGraphDegree
    URMPostorderGraphFeasible
    URMPostorderGraphUniform
    URMPostorderGraphOperate
    URMPostorderGraphResponse
    URMPostorderGraphDecision
    URMPostorderGraphRival
    URMPostorderGraphReference
    URMPostorderGraphProfiles
    URMPostorderGraphWitnesses
    URMPostorderGraphWinners
    URMPostorderGraphPending
    URMPostorderGraphPendingCost
    URMPostorderGraphTariff
    URMPostorderGraphStrategy
    URMPostorderGraphPendingFuel
    URMPostorderGraphOptimal
    URMPostorderGraphWork
    URMPostorderGraphExtent
    URMPostorderGraphBitmap
    URMPostorderGraphCompact
    URMPostorderGraphCompactBounds
    URMPostorderGraphBatchProbe
    URMPostorderGraphBatchFlags
    URMPostorderGraphBatchCosts
    URMPostorderGraphPacked
    URMPostorderGraphExactRows
    URMPostorderGraphSignedRows
    URMPostorderGraphSignedPlan
    URMPostorderGraphSignedPacket
    URMPostorderGraphDuel
    URMPostorderGraphRipple
    URMPostorderGraphFullScore
    URMPostorderGraphMeasure
    URMPostorderGraphFineInsert
    URMPostorderGraphFineWorker
    URMPostorderGraphFinePacket
    URMPostorderGraphOperands
    URMPostorderGraphRippleWorker
    URMPostorderGraphRipplePacket
    URMPostorderGraphOfferBudget
    URMPostorderGraphForestFields
    URMPostorderGraphForestKey
    URMPostorderGraphForestTrial
    URMPostorderGraphForestPins
    URMPostorderGraphPendingGrowth
    URMPostorderGraphPendingSpace
)
roots=(
    URMPostorderFlowWork URMPostorderComponents URMPostorderGrouping
    URMPostorderTrialEdge URMPostorderTrialReuse
    URMPostorderGraphAdjacency
    URMPostorderGraphMachine
    URMPostorderTrialAction
    URMPostorderTrialBranches
    URMPostorderGraphSimple
    URMPostorderGraphRun
    URMPostorderGraphReslot
    URMPostorderTrialClose
    URMPostorderGraphSerial
    URMPostorderGraphQuery
    URMPostorderGraphCursor
    URMPostorderGraphSweep
    URMPostorderGraphMatrix
    URMPostorderGraphLinks
    URMPostorderGraphCopies
    URMPostorderGraphTerminals
    URMPostorderGraphLimits
    URMPostorderGraphReply
    URMPostorderGraphAllowances
    URMPostorderGraphClient
    URMPostorderGraphSpace
    URMPostorderGraphAnswer
    URMPostorderGraphExchange
    URMPostorderGraphWeave
    URMPostorderGraphCapacity
    URMPostorderGraphPreparation
    URMPostorderGraphScratch
    URMPostorderGraphAttempt
    URMPostorderGraphSchedule
    URMPostorderGraphReset
    URMPostorderGraphSeparate
    URMPostorderGraphPairing
    URMPostorderGraphFirst
    URMPostorderGraphScatter
    URMPostorderGraphSpool
    URMPostorderGraphFan
    URMPostorderGraphChildren
    URMPostorderGraphExpand
    URMPostorderGraphFrame
    URMPostorderGraphAgenda
    URMPostorderGraphTraversal
    URMPostorderGraphDescent
    URMPostorderGraphGrow
    URMPostorderGraphGuess
    URMPostorderGraphRepeat
    URMPostorderGraphPlanner
    URMPostorderGraphUnpack
    URMPostorderGraphRestore
    URMPostorderGraphMask
    URMPostorderGraphCensus
    URMPostorderGraphCoverage
    URMPostorderGraphClaim
    URMPostorderGraphOwners
    URMPostorderGraphGroups
    URMPostorderGraphVolume
    URMPostorderGraphAllocate
    URMPostorderGraphTrim
    URMPostorderGraphChain
    URMPostorderGraphPrune
    URMPostorderGraphAddresses
    URMPostorderGraphResume
    URMPostorderGraphTrimmed
    URMPostorderGraphAllot
    URMPostorderGraphOccupy
    URMPostorderGraphDress
    URMPostorderGraphWrite
    URMPostorderGraphEdits
    URMPostorderGraphHandoff
    URMPostorderGraphService
    URMPostorderGraphPipeline
    URMPostorderGraphCommit
    URMPostorderGraphSlice
    URMPostorderGraphDirectory
    URMPostorderGraphFringe
    URMPostorderGraphPick
    URMPostorderGraphGathered
    URMPostorderGraphRouteFields
    URMPostorderGraphFringeWalk
    URMPostorderGraphLedger
    URMPostorderGraphTeller
    URMPostorderGraphDispatch
    URMPostorderGraphOffers
    URMPostorderGraphSession
    URMPostorderGraphReadout
    URMPostorderGraphCompetition
    URMPostorderGraphRespond
    URMPostorderGraphLabelFile
    URMPostorderGraphRouted
    URMPostorderGraphAttend
    URMPostorderGraphAttended
    URMPostorderGraphCounters
    URMPostorderGraphIntegrated
    URMPostorderGraphTyped
    URMPostorderGraphRefine
    URMPostorderGraphRuler
    URMPostorderGraphMeters
    URMPostorderGraphZeroProbe
    URMPostorderGraphPacketReply
    URMPostorderGraphOrdinal
    URMPostorderGraphTicket
    URMPostorderGraphIssue
    URMPostorderGraphOpcode
    URMPostorderGraphSplice
    URMPostorderGraphSelector
    URMPostorderGraphJunction
    URMPostorderGraphDegree
    URMPostorderGraphFeasible
    URMPostorderGraphUniform
    URMPostorderGraphOperate
    URMPostorderGraphResponse
    URMPostorderGraphDecision
    URMPostorderGraphRival
    URMPostorderGraphReference
    URMPostorderGraphProfiles
    URMPostorderGraphWitnesses
    URMPostorderGraphWinners
    URMPostorderGraphPending
    URMPostorderGraphPendingCost
    URMPostorderGraphTariff
    URMPostorderGraphStrategy
    URMPostorderGraphPendingFuel
    URMPostorderGraphOptimal
    URMPostorderGraphWork
    URMPostorderGraphExtent
    URMPostorderGraphBitmap
    URMPostorderGraphCompact
    URMPostorderGraphCompactBounds
    URMPostorderGraphBatchProbe
    URMPostorderGraphBatchFlags
    URMPostorderGraphBatchCosts
    URMPostorderGraphPacked
    URMPostorderGraphExactRows
    URMPostorderGraphSignedRows
    URMPostorderGraphSignedPlan
    URMPostorderGraphSignedPacket
    URMPostorderGraphDuel
    URMPostorderGraphRipple
    URMPostorderGraphFullScore
    URMPostorderGraphMeasure
    URMPostorderGraphFineInsert
    URMPostorderGraphFineWorker
    URMPostorderGraphFinePacket
    URMPostorderGraphOperands
    URMPostorderGraphRippleWorker
    URMPostorderGraphRipplePacket
    URMPostorderGraphOfferBudget
    URMPostorderGraphForestFields
    URMPostorderGraphForestKey
    URMPostorderGraphForestTrial
    URMPostorderGraphForestPins
    URMPostorderGraphPendingGrowth
    URMPostorderGraphPendingSpace
)

check_lean() {
    local log=$1
    shift
    if ! "$toolchain/bin/lean" -M49152 -j1 --trust=0 "$@" > "$log" 2>&1; then
        cat "$log" >&2
        return 1
    fi
    cat "$log"
}

for mod in "${modules[@]}"; do
    file="$src/$mod.lean"
    if grep -Ew 'sorry|sorryAx|admit|native_decide|axiom|unsafe' "$file"; then
        exit 1
    else
        test "$?" = 1
    fi
    sha256sum "$file" >> "$out/sources.sha256"
    check_lean "$out/$mod.log" --root="$src" -o "$out/$mod.olean" "$file"
    test -s "$out/$mod.olean"
    cat "$out/$mod.log" >> "$out/checked.log"
done
sha256sum -c "$out/sources.sha256"
for mod in "${roots[@]}"; do
    python3 -B "$src/urm-repair-log.py" --through "$mod" "$out/checked.log"
done

# Check compiled declarations independently on top of Init. The axiom
# audit below includes generated constants skipped by kernel replay.
cat > "$out/Replay.lean" <<'LEAN'
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  let root::mods := args | throw (IO.userError "expected toolchain path and modules")
  initSearchPath root
  let base ← importModules #[{module := `Init}] {} 0
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  for m in mods do
    let parts ← readModuleDataParts #[← findOLean m.toName]
    if h : parts.size = 0 then throw (IO.userError "read failed") else
    let (data,_) := parts[0]
    if data.constants.size == 0 then throw (IO.userError "empty module")
    for ci in data.constants do
      if all.contains ci.name then throw (IO.userError s!"duplicate {ci.name}")
      all := all.insert ci.name ci
      if ci.isUnsafe || ci.isPartial then skip := skip + 1
    IO.println s!"{m} {data.constants.size}"
  discard <| base.toKernelEnv.replay all
  IO.println s!"PASS replay on Init, {mods.length} modules, {all.size} declarations, {skip} unsafe or partial skipped"
LEAN
cat > "$out/Audit.lean" <<'LEAN'
import Lean
import URMPostorderFlowWork
import URMPostorderComponents
import URMPostorderGrouping
import URMPostorderTrialEdge
import URMPostorderTrialReuse
import URMPostorderTrialAction
import URMPostorderTrialBranches
import URMPostorderGraphSimple
import URMPostorderGraphRun
import URMPostorderGraphReslot
import URMPostorderTrialClose
import URMPostorderGraphSerial
import URMPostorderGraphMachine
import URMPostorderGraphAdjacency
import URMPostorderGraphQuery
import URMPostorderGraphCursor
import URMPostorderGraphSweep
import URMPostorderGraphMatrix
import URMPostorderGraphLinks
import URMPostorderGraphCopies
import URMPostorderGraphTerminals
import URMPostorderGraphLimits
import URMPostorderGraphReply
import URMPostorderGraphAllowances
import URMPostorderGraphClient
import URMPostorderGraphSpace
import URMPostorderGraphAnswer
import URMPostorderGraphExchange
import URMPostorderGraphWeave
import URMPostorderGraphCapacity
import URMPostorderGraphPreparation
import URMPostorderGraphScratch
import URMPostorderGraphAttempt
import URMPostorderGraphSchedule
import URMPostorderGraphReset
import URMPostorderGraphSeparate
import URMPostorderGraphPairing
import URMPostorderGraphFirst
import URMPostorderGraphScatter
import URMPostorderGraphSpool
import URMPostorderGraphFan
import URMPostorderGraphChildren
import URMPostorderGraphExpand
import URMPostorderGraphFrame
import URMPostorderGraphAgenda
import URMPostorderGraphTraversal
import URMPostorderGraphDescent
import URMPostorderGraphGrow
import URMPostorderGraphGuess
import URMPostorderGraphRepeat
import URMPostorderGraphPlanner
import URMPostorderGraphUnpack
import URMPostorderGraphAllocate
import URMPostorderGraphPipeline
import URMPostorderGraphCommit
import URMPostorderGraphSlice
import URMPostorderGraphDirectory
import URMPostorderGraphFringe
import URMPostorderGraphPick
import URMPostorderGraphGathered
import URMPostorderGraphRouteFields
import URMPostorderGraphFringeWalk
import URMPostorderGraphLedger
import URMPostorderGraphTeller
import URMPostorderGraphDispatch
import URMPostorderGraphOffers
import URMPostorderGraphSession
import URMPostorderGraphReadout
import URMPostorderGraphCompetition
import URMPostorderGraphRespond
import URMPostorderGraphLabelFile
import URMPostorderGraphRouted
import URMPostorderGraphAttend
import URMPostorderGraphAttended
import URMPostorderGraphCounters
import URMPostorderGraphIntegrated
import URMPostorderGraphTyped
import URMPostorderGraphRefine
import URMPostorderGraphRuler
import URMPostorderGraphMeters
import URMPostorderGraphZeroProbe
import URMPostorderGraphPacketReply
import URMPostorderGraphOrdinal
import URMPostorderGraphTicket
import URMPostorderGraphIssue
import URMPostorderGraphOpcode
import URMPostorderGraphSplice
import URMPostorderGraphSelector
import URMPostorderGraphJunction
import URMPostorderGraphDegree
import URMPostorderGraphFeasible
import URMPostorderGraphUniform
import URMPostorderGraphOperate
import URMPostorderGraphResponse
import URMPostorderGraphDecision
import URMPostorderGraphRival
import URMPostorderGraphReference
import URMPostorderGraphProfiles
import URMPostorderGraphWitnesses
import URMPostorderGraphWinners
import URMPostorderGraphPending
import URMPostorderGraphPendingCost
import URMPostorderGraphTariff
import URMPostorderGraphStrategy
import URMPostorderGraphPendingFuel
import URMPostorderGraphOptimal
import URMPostorderGraphWork
import URMPostorderGraphExtent
import URMPostorderGraphBitmap
import URMPostorderGraphCompact
import URMPostorderGraphCompactBounds
import URMPostorderGraphBatchProbe
import URMPostorderGraphBatchFlags
import URMPostorderGraphBatchCosts
import URMPostorderGraphPacked
import URMPostorderGraphExactRows
import URMPostorderGraphSignedRows
import URMPostorderGraphSignedPlan
import URMPostorderGraphSignedPacket
import URMPostorderGraphDuel
import URMPostorderGraphRipple
import URMPostorderGraphFullScore
import URMPostorderGraphMeasure
import URMPostorderGraphFineInsert
import URMPostorderGraphFineWorker
import URMPostorderGraphFinePacket
import URMPostorderGraphOperands
import URMPostorderGraphRippleWorker
import URMPostorderGraphRipplePacket
import URMPostorderGraphOfferBudget
import URMPostorderGraphForestFields
import URMPostorderGraphForestKey
import URMPostorderGraphForestTrial
import URMPostorderGraphForestPins
import URMPostorderGraphPendingGrowth
import URMPostorderGraphPendingSpace
import URMPostorderGraphEdits
import URMPostorderGraphDress
open Lean
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut nmods : Nat := 0
  let mut seen : NameSet := {}
  for mn in env.header.moduleNames, data in env.header.moduleData do
    if mn.toString.startsWith "URMPostorder" then
      for ci in data.constants do
        if (env.find? ci.name).isNone then throwError "missing {ci.name}"
        let axs ← collectAxioms ci.name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected {ax} in {ci.name}"
          seen := seen.insert ax
        total := total + 1
      nmods := nmods + 1
      logInfo m!"{mn} {data.constants.size}"
  unless nmods == 218 do throwError "unexpected module count"
  logInfo m!"PASS {total} declarations, {nmods} modules, dependencies {seen.toList}"
LEAN
cat > "$out/Test.lean" <<'LEAN'
import URMPostorderFlowWork
import URMPostorderComponents
import URMPostorderGrouping
import URMPostorderTrialEdge
import URMPostorderTrialReuse
import URMPostorderTrialAction
import URMPostorderTrialBranches
import URMPostorderGraphSimple
import URMPostorderGraphRun
import URMPostorderGraphReslot
import URMPostorderTrialClose
import URMPostorderGraphMachine
import URMPostorderGraphAdjacency
import URMPostorderGraphQuery
import URMPostorderGraphCursor
import URMPostorderGraphSweep
import URMPostorderGraphMatrix
import URMPostorderGraphLinks
import URMPostorderGraphCopies
import URMPostorderGraphTerminals
import URMPostorderGraphLimits
import URMPostorderGraphReply
import URMPostorderGraphAllowances
import URMPostorderGraphClient
import URMPostorderGraphSpace
import URMPostorderGraphAnswer
import URMPostorderGraphExchange
import URMPostorderGraphWeave
import URMPostorderGraphCapacity
import URMPostorderGraphPreparation
import URMPostorderGraphScratch
import URMPostorderGraphAttempt
import URMPostorderGraphSchedule
import URMPostorderGraphReset
import URMPostorderGraphSeparate
import URMPostorderGraphPairing
import URMPostorderGraphFirst
open URMBitRun

def expect (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

def packetTest (p w m v : Nat) (tail : List Bool) : IO Unit := do
  let l := Packet.stride p w
  let payload := (List.range (l*m)).map (fun i => v.testBit i)
  let bits := Packet.file p w m payload
  let mut s := Packet.start (bits ++ tail)
  for _ in [:Packet.time p w m] do
    expect (Packet.cells s ≤ 5*bits.length+tail.length+7) "space"
    let some t := Packet.step s | throw (IO.userError "early halt")
    s := t
  expect (s == Packet.finish p w m payload tail && (Packet.step s).isNone) "end"
  let mut bad := Packet.start bits.dropLast
  for _ in [:Packet.time p w m] do
    let some t := Packet.step bad | break
    bad := t
  expect (bad.pc != .done && (Packet.step bad).isNone) "short"

open URMBitRun.Trial

def clockTest (d a : Nat) : IO Unit := do
  let mut s := start d a
  let mut count := 0
  for _ in [:d*(5*2^a-2)] do
    expect (cells s ≤ d+a+2) "clock size"
    for w in mark s do
      expect (value w == 2^a-1-count%(2^a) && w.length == a) "wrong trial"
      count := count + 1
    let some t := step s | throw (IO.userError "clock stop")
    s := t
  expect (count == d*2^a && s == start 0 a && (step s).isNone) "clock end"

def callTest (d a : Nat) : IO Unit := do
  let f : Handler (List Bool × List Nat) := fun (w,saved,xs) =>
    match saved with
    | [] => (false,[],w,xs)
    | bits => (true,bits,[],value bits :: xs)
  let mut s := (start d a,([] : Word),([] : List Nat))
  for _ in [:d*(6*2^a-2)] do
    let some t := drive f s | throw (IO.userError "client stop")
    s := t
  expect ((drive f s).isNone && s.1 == start 0 a && s.2.1 == [] &&
    s.2.2 == (List.replicate d (List.range (2^a))).flatten) "restoration"

def gridTest (j h l r : Nat) : IO Unit := do
  let xs := List.range l
  let ys := List.range r
  let one := fun (x y k : Nat) =>
    if (x+y+k)%3 == 0 then none else some ((x*101+y*11+k)%13)
  let a := j+(j+h)
  let mut s := start 1 a
  let mut res : List Nat := []
  for _ in [:cycle a] do
    for w in mark s do
      res := update (grid j h xs ys one) List.cons w res
    let some t := step s | throw (IO.userError "grid stop")
    s := t
  expect (res == raw h xs ys one) "row order"

-- A synthetic client tests switching and ordered node closes.
-- Its high-level callbacks have no claim to be single bit steps.
def processTest (d j h : Nat) : IO Unit := do
  let a := j+(j+h)
  let jobs : Jobs (List (List Nat)) Nat Nat Nat (List Nat) := {
    left := fun prev => List.range (prev.length % (2^j+1))
    right := fun _ => List.range (2^j)
    branch := fun prev i k t =>
      if (i+k+t+prev.length)%4 == 0 then none else some (i*100+k*10+t)
    put := List.cons
    empty := []
    save := fun prev rows => rows::prev }
  let x := (([] : List (List Nat)),([] : List Nat))
  let bits := Packet.file 2 1 1 (List.replicate 8 false)
  let prep : Process.Setup (List (List Nat) × List Nat) → Option _ :=
    fun (p,_,_) => if p.pc == .done then some (Packet.start [],start d a,x) else none
  let run := Process.step x prep (fun (w,y) => (true,w,jobs.event j h (value w) y))
  let mut u := Process.Phase.input (bits |> Packet.start)
  for _ in [:Packet.time 2 1 1+3+d*cycle a] do
    let some next := run u | throw (IO.userError "early phase halt")
    u := next
  let .solve (clock,y) := u | throw (IO.userError "wrong phase")
  expect (clock == start 0 a && (run u).isNone && y == (jobs.eval h d [], [])) "node closes"

-- Independent oracle: inspect every side, counting outgoing occurrences.
private def compareCut (es : List (Nat × Nat)) (n : Nat) : IO Unit := do
  let mut best := es.length + 1
  for mask in [:2^n] do
    if mask.testBit 0 && !mask.testBit (n-1) then
      let mut count := 0
      for (x,y) in es do
        if mask.testBit x && !mask.testBit y then count := count + 1
      best := min best count
  for r in [:4] do
    let (runs,tests,cut) := URMSeparator.Flow.measured es 0 (n-1) r
    expect (cut == URMSeparator.Flow.decideCut es 0 (n-1) r && runs ≤ r+1 &&
      tests ≤ runs*es.length*es.length) "frontier charge"
    match cut with
    | none => expect (best > r) "missed directed cut"
    | some side =>
      let out := es.filter fun (x,y) => side.contains x && !side.contains y
      expect (side.contains 0 && !side.contains (n-1) && out.length == best && best ≤ r)
        "nonminimum directed cut"

private def reachable (adj : Nat → Nat → Bool) (live : List Nat) (s : Nat) : List Nat := Id.run do
  let mut seen := [s]
  for _ in live do
    seen := live.filter fun x => x == s || seen.any fun y => adj x y || adj y x
  return seen

-- Number the raw stack in base three with the most recently pushed
-- digit least significant. A reply may arrive at any offer.
private def terminalTests : IO Unit := do
  let mut walks := 0
  let mut leaves := 0
  for n in [:6] do
    let total := 3^n
    for stop in [:total+1] do
      let mut s := Graph.Terminals.start n
      let mut steps := 0
      let mut count := 0
      for _ in [:3*total+n] do
        expect (Graph.Terminals.cells s ≤ 2*n+2 && s.todo+s.stack.length == n) "terminal storage"
        let mut yes := false
        if Graph.Terminals.offers s == 1 then
          let mut rank := 0
          for c in s.stack.reverse do
            rank := 3*rank + (if c == some true then 0 else if c == some false then 1 else 2)
          expect (s.stack.length == n && rank == count) "terminal assignment order"
          yes := count == stop
          count := count+1
        let some t := Graph.Terminals.step yes s | break
        s := t
        steps := steps+1
      expect ((Graph.Terminals.step false s).isNone && (Graph.Terminals.step true s).isNone && steps+2 ≤ 3*count+n)
        "terminal halt or time"
      if stop == total then
        expect (s == ⟨.up,n,[]⟩ && count == total && steps+2 == 3*count) "terminal exhaustion"
      else
        expect (s.pc == .hit && s.stack.length == n && count == stop+1) "terminal early exit"
      walks := walks+1
      leaves := leaves+count
  IO.println s!"PASS {walks} terminal walks with {leaves} offers, all stopping positions through depth five"

-- Force exhaustion and check both stacks of each counter after every
-- update. A constantly positive cut reply must still fail on overflow.
open URMBitRun.Graph in
private def limitTests : IO Unit := do
  let mut leaves := 0
  let mut blocked := 0
  for n in [:6] do
    for k in [:4] do
      let mut v := Limits.pack k (Terminals.start n)
      for _ in [:3*3^n-2] do
        expect (Limits.storage v ≤ 5*k+3*n+2) "online size storage"
        for c in [none,some true,some false] do
          let used := v.1.stack.count c
          let cap := if c.isNone then k else 2*k
          expect (v.2 c == (cap-used,used-cap)) "wrong remaining or excess marks"
        if Terminals.offers v.1 == 1 then
          leaves := leaves+1
          let w := v.1.stack
          let ok := w.count none ≤ k && w.count (some true) ≤ 2*k && w.count (some false) ≤ 2*k
          let some y := Limits.machine (fun _ r => r == k-w.count none) v
            | throw (IO.userError "missing limit reply")
          expect ((y.1.pc == .hit) == ok) "size test or residual budget"
          if !ok then blocked := blocked+1
        let some t := Limits.machine (fun _ _ => false) v | throw (IO.userError "limit halt")
        v := t
      expect (v.1 == ⟨.up,n,[]⟩ && (Limits.machine (fun _ _ => false) v).isNone) "limit exhaustion"
      for c in [none,some true,some false] do
        expect (v.2 c == (if c.isNone then k else 2*k,0)) "limit restoration"
  IO.println s!"PASS {leaves} size tests, {blocked} rejected before flow, all counters restored"

private def splitChecks (n code : Nat) : IO Unit := do
  let u := List.range n
  -- One orientation, symmetrized for the component oracle.
  let adj := fun (x y : Nat) => x < y && code.testBit (y*(y-1)/2+x)
  let mut best := n+1
  for mask in [:2^(n-2)] do
    let live := u.filter fun x => x == 0 || x == n-1 || !mask.testBit (x-1)
    if !(reachable adj live 0).contains (n-1) then best := min best (n-live.length)
  for r in [:n-1] do
    match URMSeparator.VertexCut.search adj u [0] [n-1] r with
    | none => expect (best > r) "missed vertex cut"
    | some (d,p) =>
      let live := u.filter fun x => !d.contains x
      expect (live.contains 0 && live.contains (n-1) && p 0 && !p (n-1) &&
        d.length == best && best ≤ r && n == live.length + d.length &&
        live.all fun x => live.all fun y => !adj x y || p x == p y) "bad vertex cut"
  let w := List.range 4
  let balanced := fun (d : List Nat) =>
    let live := u.filter fun x => !d.contains x
    live.all fun x => ((reachable adj live x).filter w.contains).length ≤ 2
  let feasible := balanced [] || u.any fun x => balanced [x]
  let (count,res) := URMSeparator.TerminalSearch.run adj u w 1
  expect (0 < count && count ≤ 81 && res.isSome == feasible) "separator decision"
  let client := fun v => URMSeparator.TerminalSearch.trial adj u w 1 (Graph.Terminals.decode w v)
  let mut s := Graph.Terminals.start w.length
  let mut v := Graph.Limits.pack 1 s
  let real := Graph.Limits.machine (Graph.Limits.cut adj u w)
  let mut calls := 0
  for _ in [:3*count+w.length-2] do
    calls := calls + Graph.Terminals.offers s
    let some t := Graph.Terminals.drive client s | break
    let some y := real v | throw (IO.userError "early size controller halt")
    expect (y.1 == t) "guarded terminal step"
    v := y
    s := t
  expect ((real v).isNone && (Graph.Terminals.drive client s).isNone && calls == count) "terminal trial count"
  match res with
  | none => expect (s == ⟨.up,w.length,[]⟩) "missed exhaustion"
  | some (d,p) =>
    let some (d',p') := client s.stack | throw (IO.userError "missing assignment")
    expect (s.pc == .hit && d == d' && u.map p == u.map p') "first separator witness"
  if let some (d,p) := res then
    let live := u.filter fun x => !d.contains x
    expect (balanced d && d.length ≤ 1 && n == live.length + d.length &&
      ([true,false].all fun b => (w.filter fun x => live.contains x && p x == b).length ≤ 2) &&
      live.all fun x => live.all fun y => !adj x y || p x == p y) "separator certificate"

def networkTests : IO Unit := do
  for code in [:512] do
    let es := ((List.range 9).filter code.testBit).map fun j => (j/3,j%3)
    compareCut es 3
    compareCut (es ++ es) 3
  -- First path 0,1,3,5. The second must cancel the middle arc.
  let trap := [(0,1),(1,3),(3,5),(0,2),(2,3),(1,4),(4,5)]
  let .inr rs := URMSeparator.Flow.augment trap 0 5 | throw (IO.userError "first path")
  expect (rs.contains (3,1) && !(rs.contains (1,3))) "wrong trap"
  let .inr ss := URMSeparator.Flow.augment rs 0 5 | throw (IO.userError "second path")
  expect (ss.contains (1,3) && !(ss.contains (3,1))) "reverse cancellation"
  compareCut trap 6
  IO.println "PASS 4100 directed cuts including loops, parallel copies and reverse cancellation"
  for code in [:64] do splitChecks 4 code
  for code in [:32] do splitChecks 5 ((code*317+23)%1024)
  IO.println "PASS 320 fixed splits and 96 balanced separators, including terminal counts and witnesses"

-- Edges covered in several bags, repeated endpoints with distinct tags,
-- skipped children and an exterior incidence at a junction below the root.
def shapeTests : IO Unit := do
  let d : URMSeparator.Bags :=
    .bag [0,3,7] 0 (.bag [0,3,8] 0 (.bag [0,8,9] 0 .empty .empty) .empty)
      (.bag [3,7,11] 0 .empty .empty)
  let records : List (Nat × Nat × Nat) :=
    [(0,8,9),(1,11,7),(2,3,0),(3,3,8),(4,7,0),(5,3,11),(6,0,8),(7,0,3)]
  let order := [2,4,7,3,6,0,1,5]
  for mask in [:256] do
    let keep := fun (i : Nat) => mask.testBit i
    let q := URMSeparator.Shape.assign Prod.snd d (records.filter fun e => keep e.1)
    expect (q.rows.map Prod.fst == order.filter keep && q.width Prod.snd ≤ 2) "bag grouping"
    if mask == 255 then expect (q.width Prod.snd == 2) "junction width"
  IO.println "PASS 256 tagged edge subsets, preorder assignment and junction widths"

def trialFieldsTest : IO Unit := do
  let mut addresses := 0
  let mut actions := 0
  for j in [:3] do
    for h in [:3] do
      let a := j+(j+h)
      for i in [:2^a] do
        let w := (List.range a).map (fun b => i.testBit b)
        let mut t := (w, Gate.ready j h)
        for _ in [:2*a+2] do
          expect (t.1.length + t.2.cells ≤ 3*a+3) "gate space"
          let some u := Gate.step t | throw (IO.userError "gate stopped early")
          t := u
        let (_, .use _ _ _ f) := t | throw (IO.userError "no fields")
        expect (t == (w, Gate.use h j j (Fields.read j h w)) && (Gate.step t).isNone &&
          value f.left == i / (2^j * 2^h) && value f.right == (i / 2^h) % 2^j &&
          value f.proposal == i % 2^h && f.close == (i == 0)) "gate address"
        addresses := addresses + 1
        if h > 0 then
          for k in [:64] do
            let q : Edge.Flags := ⟨k.testBit 0,k.testBit 1,k.testBit 2,
              k.testBit 3,k.testBit 4,k.testBit 5⟩
            let x : Edge.State := ⟨q,.pass,false,true⟩
            let mut u := (w,Gate.ready j h,x)
            for b in [:3*a+5] do
              expect (u.1.length + Gate.size Edge.bits u.2 ≤ 3*a+13) "edge space"
              let (done,v) := Gate.dispatch Edge.step u
              expect (done == (b == 3*a+4)) "edge return"
              u := v
            expect (u == (w,Gate.ready j h,Edge.act f x)) "edge action"
            actions := actions + 1
  IO.println s!"PASS {addresses} address splits and {actions} masked edge classifications"

def lookupTest : IO Unit := do
  let mut tests := 0
  let rows : List Word := [[],[true,false],[false],[true,false,true,true]]
  for xs in [[],rows.take 1,rows] do
    for ys in [[],rows.drop 2,rows.reverse] do
      for j in [:3] do
        for h in [:3] do
          let a := j+(j+h)
          for i in [:2^a] do
            let w := (List.range a).map (fun b => i.testBit b)
            let mut u := (w,Gate.ready j h,Lookup.tables xs ys)
            let mut halted := false
            for _ in [:3*a+4+Lookup.time xs j+Lookup.time ys j] do
              expect (u.1.length + Gate.size Lookup.store u.2 ≤
                3*a+3+Lookup.space xs ys) "operand space"
              let (done,v) := Gate.dispatch Lookup.route u
              u := v
              if done then
                halted := true
                break
            expect (halted && u == (w,Gate.ready j h,Lookup.result xs ys (Fields.read j h w)))
              "operand hit, miss or restoration"
            tests := tests + 1
  IO.println s!"PASS {tests} two-operand fetches, including empty rows, misses and restoration"

def reuseTest : IO Unit := do
  -- Each proposal bit writes two presence bits, the row tops,
  -- that bit and the close flag to six observation stacks.
  let observe := fun (q : Reuse.Request) (b : Bool) =>
    (q.left.map List.head?,q.right.map List.head?,b,q.close)
  let worker : Reuse.Client (List (Option (Option Bool) × Option (Option Bool) × Bool × Bool)) :=
    fun (q,x) => match q.proposal with
      | [] => none
      | b::p => some ({q with proposal := p},observe q b :: x)
  let rows : List Word := [[],[true,false],[false],[true,false,true,true]]
  let mut tests := 0
  let mut calls := 0
  for xs in [[],rows.take 1,rows] do
    for ys in [[],rows.drop 2,rows.reverse] do
      for j in [:3] do
        for h in [:3] do
          let a := j+(j+h)
          let words := rounds a 2
          let want := words.flatMap fun w =>
            let q := Reuse.ask xs ys (Fields.read j h w)
            q.proposal.reverse.map (observe q)
          let mut u := (start 2 a,Reuse.ready j h xs ys [])
          let run := drive (Reuse.dispatch worker)
          for _ in [:2*cycle a + words.length*(3*a+3+Reuse.overhead xs ys j h)] do
            expect (live (Gate.size (Reuse.size (fun obs => 6*obs.length))) u ≤
              2+a+2+(2*a+3+Reuse.allowance xs ys (6*want.length))) "reuse space"
            let some v := run u | break
            u := v
          expect ((run u).isNone && u == (start 0 a,Reuse.ready j h xs ys want))
            "reused operands and worker outputs"
          tests := tests+1
          calls := calls+words.length
  IO.println s!"PASS {tests} double passes, {calls} reusable two-operand calls"

-- Move names between dictionary-format tapes: take the first names of
-- a dictionary onto a register stack, give them back in reverse order and
-- check that both tapes return to their start. A short source stalls.
open URMBitRun.Graph.Cursor in
def cursorTest : IO Unit := do
  let mut moved := 0
  let mut stalled := 0
  for p in [:4] do
    for k in [:5] do
      let all : List (BitVec p) := (List.range (k+3)).map fun i => BitVec.ofNat p (i*2+1)
      let mut ds := all
      let mut regs : List (BitVec p) := []
      let mut b : Tape := []
      let cap := p + 2*((Graph.Dict.file all).length) + 2
      for _ in [:k] do
        let mut x := BitVec.ofNat p 0
        match ds with
        | y :: rest => x := y; ds := rest
        | [] => throw (IO.userError "short dictionary")
        let mut s := start p (Graph.Dict.file (x :: ds)) b
        for _ in [:time p] do
          expect (cells s ≤ cap) "cursor peak"
          let some t := step s | throw (IO.userError "cursor halt")
          s := t
        regs := x :: regs
        b := Graph.Dict.file regs
        expect (s == finish (Graph.Dict.file ds) b && (step s).isNone) "cursor take"
        moved := moved+1
      for _ in [:k] do
        let mut x := BitVec.ofNat p 0
        match regs with
        | y :: rest => x := y; regs := rest
        | [] => throw (IO.userError "short registers")
        let mut s := start p b (Graph.Dict.file ds)
        for _ in [:time p] do
          expect (cells s ≤ cap) "cursor peak"
          let some t := step s | throw (IO.userError "cursor halt")
          s := t
        ds := x :: ds
        b := Graph.Dict.file regs
        expect (s == finish b (Graph.Dict.file ds) && (step s).isNone) "cursor give"
        moved := moved+1
      expect (ds == all && b == [] && regs == []) "cursor restoration"
  for p in [:4] do
    for k in [:p] do
      let x := BitVec.ofNat p 5
      let short : Tape := (Graph.Dict.entry x).drop (p-k)
      let mut s := start p short []
      for _ in [:k] do
        let some t := step s | throw (IO.userError "cursor stopped early")
        s := t
      expect (s.clock == p-k && s.src == [] && s.via.length == k && (step s).isNone) "cursor stall"
      stalled := stalled+1
  IO.println s!"PASS {moved} name moves between dictionary tapes with restoration, {stalled} stalled short sources"

-- Enumerate two dictionaries with the physical sweep: every ordered pair
-- is asked once, the answers arrive row-major on the bit stack and both
-- dictionaries return to their start. Zero-bit names are enumerated by
-- their count marks alone. A short source stalls.
open URMBitRun.Graph.Sweep in
def sweepTest : IO Unit := do
  let mut tested := 0
  let mut pairs := 0
  let mut stalled := 0
  for p in [:4] do
    for n in [:5] do
      let es : List (Graph.Row p 2) := (List.range n).map fun i =>
        ((BitVec.ofNat p (i+1),BitVec.ofNat p (3*i)),i%2 == 0,i%2 == 1,BitVec.ofNat 3 i)
      let ts := Graph.Probe.tape (Graph.columns es)
      let xs : List (BitVec p) := (List.range (p+1)).map fun i => BitVec.ofNat p (i*2+1)
      let ys : List (BitVec p) := (List.range (p+2)).map fun i => BitVec.ofNat p (i+2)
      let want : List Bool := xs.flatMap fun x => ys.map fun y =>
        es.any fun e => e.1.1.toNat == x.toNat && e.1.2.toNat == y.toNat
      expect (Graph.Sweep.table es xs ys == want) "sweep table against the records"
      let mut s := Graph.Sweep.start es.length xs ys ts
      for _ in [:Graph.Sweep.time xs.length ys.length p es.length] do
        expect (Graph.Sweep.cells s ≤ Graph.Sweep.space es.length p xs.length ys.length) "sweep peak"
        let some t := Graph.Sweep.step s | throw (IO.userError "sweep halted")
        s := t
      expect (s == Graph.Sweep.finish es.length xs ys ts (Graph.Sweep.table es xs ys).reverse && (Graph.Sweep.step s).isNone &&
        s.out == want.reverse) "sweep answers or restoration"
      tested := tested+1
      pairs := pairs+xs.length*ys.length
  -- A left dictionary shorter than its count stalls in the first move.
  for p in [:4] do
    for k in [:p] do
      let x := BitVec.ofNat p 5
      let short : Graph.Sweep.Tape := (Graph.Dict.entry x).drop (p-k)
      let mut s : Graph.Sweep.State := ⟨.pop .load, p, 0, 2, 0, 0, 0, 0, short, [], [], [], [], [], [],
        ⟨.done, 0, 0, [], [], [], [], true, false⟩, []⟩
      for _ in [:k] do
        let some t := Graph.Sweep.step s | throw (IO.userError "sweep stopped early")
        s := t
      expect (s.a == [] && (Graph.Sweep.step s).isNone) "short dictionary stall"
      stalled := stalled+1
  IO.println s!"PASS {tested} sweeps with {pairs} ordered pairs, row-major answers and restoration, {stalled} stalled short dictionaries"

-- Form every directed query from two dictionary names, run the probe
-- and restore both registers. Unequal registers stall in the formation.
open URMBitRun.Graph.Query in
def queryTest : IO Unit := do
  let mut tested := 0
  let mut stalled := 0
  for p in [:4] do
    for n in [:5] do
      let es : List (Graph.Row p 2) := (List.range n).map fun i =>
        ((BitVec.ofNat p (i+1),BitVec.ofNat p (3*i)),i%2 == 0,i%2 == 1,BitVec.ofNat 3 i)
      let tape := Graph.Probe.tape (Graph.columns es)
      for x in [:2^p] do
        for y in [:2^p] do
          let X := BitVec.ofNat p x
          let Y := BitVec.ofNat p y
          let hit := es.any fun e => e.1.1.toNat == x && e.1.2.toNat == y
          let mut s := start n X Y tape
          for _ in [:time n p] do
            expect (cells s ≤ space n p) "query peak"
            let some t := step s | throw (IO.userError "query halted")
            s := t
          expect (s == finish n X Y tape hit && (step s).isNone &&
            s.probe.seen == Graph.Probe.adj p n (Graph.columns es) x y) "query answer or restoration"
          tested := tested+1
  -- The shorter register empties first and the formation stalls there.
  for p in [:4] do
    for k in [:p] do
      let x := BitVec.ofNat p 5
      let mut s : URMBitRun.Graph.Query.State := ⟨Mode.form,Graph.Dict.entry x,(Graph.Dict.entry x).drop (k+1),
        Graph.Probe.start 0 [] []⟩
      for _ in [:p-k-1] do
        let some t := step s | throw (IO.userError "formation stopped early")
        s := t
      expect (s.left.length == k+1 && s.right == [] && (step s).isNone &&
        (step ⟨Mode.form,s.right,s.left,Graph.Probe.start 0 [] []⟩).isNone) "unequal registers"
      stalled := stalled+2
  IO.println s!"PASS {tested} formed directed queries with register restoration, {stalled} stalled unequal registers"

def probeTests : IO Unit := do
  let mut tested := 0
  for p in [:4] do
    for n in [:5] do
      let es : List (Graph.Row p 2) := (List.range n).map fun i =>
        ((BitVec.ofNat p (i+1),BitVec.ofNat p (3*i)),i%2 == 0,i%2 == 1,BitVec.ofNat 3 i)
      let c := Graph.columns es
      let tape := Graph.Probe.tape c
      for x in [:2^p+1] do
        for y in [:2^p+1] do
          let hit := es.any fun e => e.1.1.toNat == x && e.1.2.toNat == y
          expect (Graph.Probe.adj p n c x y == hit) "directed probe, including overflow"
          if x < 2^p && y < 2^p then
            let q := Graph.Probe.key (BitVec.ofNat p x) (BitVec.ofNat p y)
            let mut s := Graph.Probe.start n q tape
            for _ in [:Graph.Probe.time n p] do
              expect (Graph.Probe.cells s == Graph.Probe.space n p) "probe space"
              let some t := Graph.Probe.step s | throw (IO.userError "probe halted")
              s := t
            expect (s == Graph.Probe.finish n q tape hit && (Graph.Probe.step s).isNone)
              "probe restoration"
            tested := tested+1
      let some snap := Graph.parse (Graph.packet es ++ [true,false])
        | throw (IO.userError "packet parse")
      let a := Graph.Probe.group snap
      let b := Graph.group snap
      expect (a.tail == [true,false] && a.trials == b.trials && a.guess == b.guess &&
        a.tree.rows.map Graph.names == b.tree.rows.map Graph.names) "probe grouping"
  IO.println s!"PASS {tested} directed probes at every prefix and 20 probe-backed searches"

def actionTests : IO Unit := do
  let mut count := 0
  let mut misses := 0
  for r in [:3] do
    for masks in [:4] do
      let c : Action.Layout := ⟨r,2,r,masks.testBit 0,masks.testBit 1⟩
      for k in [:32] do
        let f : Row.Fields := ⟨List.replicate r true,k.testBit 0,k.testBit 1,
          List.replicate r false,[false,true],k.testBit 2,k.testBit 3,
          List.replicate r (k.testBit 4),[true]⟩
        for mode in [:4] do
          let scan := fun (_ : Word) (take : Bool) =>
            if mode.testBit take.toNat then some 0 else none
          let gotRows := raw 3 [f.row,f.row] Graph.Script.dummy
            (Branches.offer c (fun _ => f) (fun _ => 1) scan)
          let want := Branches.alternatives c f 1 (scan [])
          expect (gotRows == want ++ want && gotRows.length ≤ 4) "ordered edge alternatives"
        let xs := [f.row]
        let ys := [[]]
        let j := 1
        let h := 2
        let a := j+(j+h)
        let mut state := Reuse.ready j h xs ys (Action.ready c .vacant false)
        for i in [:2^a] do
          let w := (List.range a).map (fun l => i.testBit l)
          let mut s := (w,state)
          let mut stopped := false
          for _ in [:3*a+4+Reuse.overhead xs ys j (Action.cost c h)] do
            expect (s.1.length + Gate.size (Reuse.size Action.bits) s.2 ≤
              3*a+3+Reuse.allowance xs ys (Action.allowance c)) "edge service peak"
            let (done,u) := Reuse.dispatch Action.step s
            s := u
            if done then
              stopped := true
              break
          let active := k.testBit 0 && k.testBit 2
          let free := !(k.testBit 1) && !(k.testBit 3)
          let same := r == 0 || !(k.testBit 4)
          let want : Edge.Action :=
            if i == 0 && !c.required then (if active then .unselected else .pass)
            else if i == 1 && active && free && same && c.allowed then .selected
            else .vacant
          state := Reuse.ready j h xs ys (Action.ready c want (i == 0))
          expect (stopped && s == (w,state)) "edge service or reset"
          count := count+1
          if i ≥ 4 then misses := misses+1
  IO.println "PASS 1536 ordered edge lists with failed scans and repeated rows"
  IO.println s!"PASS {count} reusable edge calls including {misses} padded misses"

def keyedTests : IO Unit := do
  let mut tested := 0
  for j in [:3] do
    for h in [:3] do
      for n in [:6] do
        let es : List (Graph.Row 3 3) := (List.range n).map fun i =>
          ((BitVec.ofNat 3 i,BitVec.ofNat 3 (i+1)),i%2 == 0,true,BitVec.ofNat 4 (9+i))
        let d := Graph.tree es
        let branch : Graph.Script.Keyed.Branch (Graph.width es) j := fun cmd x y i =>
          let k := match cmd with
            | .leaf => i
            | .join => value x + 2*value y + i
            | .one (.add a) => value x + a.val + i
            | .one (.drop a) => value x + a.val + 2*i
            | .one (.edge _ _ _ _ cost) => value x + cost.natAbs + i
          if (k+n)%5 == 3 then none else some (BitVec.ofNat j k,[k.testBit 0,k.testBit 1])
        let a := Graph.Script.Keyed.rules (fun x y => if x == y then [] else x) branch
        let jobs := Graph.Script.jobs a
        let init := ((Graph.Script.emit d [],[]),([] : Graph.Script.Table))
        let out := (rounds (j+(j+h)) d.nodes).foldr (fun u => jobs.event j h (value u)) init
        let want := Graph.Script.table a h d
        expect (out == (([],[want]),[]) && want.length ≤ 2^j) "keyed scheduled script"
        tested := tested+1
  IO.println s!"PASS {tested} keyed postorder jobs against recursive tables"

-- Deep and wide numbered trees beyond the packet fixtures: the serial
-- pass must reproduce the reverse script tape and stop at its bound.
open URMBitRun.Graph.Serial URMBitRun.Graph.Script in
private def spine : Nat → Code 1 0 1
  | 0 => .leaf
  | n+1 =>
    if n % 3 == 0 then .add 0 ⟨n % 2, by omega⟩ (spine n)
    else if n % 3 == 1 then .drop 0 ⟨(n+1) % 2, by omega⟩ (spine n)
    else .edge ((BitVec.ofNat 1 0, BitVec.ofNat 1 1), true, n % 2 == 0, BitVec.ofNat 1 1)
      ⟨n % 2, by omega⟩ ⟨(n+1) % 2, by omega⟩ (spine n)

open URMBitRun.Graph.Serial URMBitRun.Graph.Script in
private def wide : Nat → Code 1 0 1
  | 0 => .leaf
  | n+1 => .join (wide n) (.add 0 ⟨1, by omega⟩ (wide n))

open URMBitRun.Graph.Serial URMBitRun.Graph.Script in
private def mixed : Nat → Code 1 0 1
  | 0 => .leaf
  | n+1 => .join (spine (n % 5)) (.edge ((BitVec.ofNat 1 1, BitVec.ofNat 1 0), false, true,
      BitVec.ofNat 1 0) ⟨0, by omega⟩ ⟨1, by omega⟩ (mixed n))

open URMBitRun.Graph.Serial URMBitRun.Graph.Script in
def serialTest : IO Unit := do
  let trees : List (Code 1 0 1) :=
    [spine 60, wide 7, mixed 40, .leaf, .join (.join .leaf .leaf) .leaf]
  let mut total := 0
  for d in trees do
    let tape := (URMBitRun.Graph.Tape.file d).reverse
    let mut s := start d
    let mut steps := 0
    unless cells s ≤ 2*(preorder d).length+6 do throw (IO.userError "serial start")
    for _ in [:time d] do
      let some t := URMBitRun.Graph.Serial.step s | throw (IO.userError "serial halt")
      s := t
      steps := steps+1
      unless cells s ≤ 2*(preorder d).length+6 do throw (IO.userError "serial peak")
    unless s == finish d && (URMBitRun.Graph.Serial.step s).isNone && s.out == tape &&
        s.slots == 2 && steps == time d do throw (IO.userError "serial output")
    -- Decoding the forward script must give the postorder commands.
    unless URMBitRun.Graph.Tape.view 0 1 s.out.reverse == emit d [] do
      throw (IO.userError "serial decode")
    total := total+steps
  IO.println s!"PASS {trees.length} serial passes on deep and wide trees, {total} steps"

-- Two sweeps of the same two dictionaries, the second with the two
-- endpoint columns paired the other way, give the directed table and its
-- aligned transpose. The matrix pass keeps the disjunction in row-major
-- order; every entry is the membership question that links asks.
open URMBitRun.Graph.Matrix in
def matrixTest : IO Unit := do
  let mut tested := 0
  let mut pairs := 0
  for p in [:4] do
    for n in [:5] do
      let es : List (Graph.Row p 2) := (List.range n).map fun i =>
        ((BitVec.ofNat p (i+1),BitVec.ofNat p (3*i)),i%2 == 0,i%2 == 1,BitVec.ofNat 3 i)
      let ts := Graph.Probe.tape (Graph.columns es)
      expect (ts.map Prod.swap == Graph.Probe.tape (Graph.columns (es.map Graph.Matrix.swap))) "transposed view"
      let xs : List (BitVec p) := (List.range (p+2)).map fun i => BitVec.ofNat p (i*2+1)
      let ys : List (BitVec p) := (List.range (p+1)).map fun i => BitVec.ofNat p (i+2)
      let mut first := Graph.Sweep.start es.length xs ys ts
      let mut second := Graph.Sweep.start es.length xs ys (ts.map Prod.swap)
      for _ in [:Graph.Sweep.time xs.length ys.length p es.length] do
        let some t := Graph.Sweep.step first | throw (IO.userError "first sweep halted")
        first := t
        let some u := Graph.Sweep.step second | throw (IO.userError "second sweep halted")
        second := u
      expect (first == Graph.Sweep.finish es.length xs ys ts (Graph.Sweep.table es xs ys).reverse &&
        (Graph.Sweep.step first).isNone && first.out == (Graph.Sweep.table es xs ys).reverse) "first sweep"
      expect (second == Graph.Sweep.finish es.length xs ys (ts.map Prod.swap)
        (Graph.Sweep.table (es.map Graph.Matrix.swap) xs ys).reverse && (Graph.Sweep.step second).isNone &&
        second.out == (Graph.Sweep.table (es.map Graph.Matrix.swap) xs ys).reverse) "second sweep"
      let mut m := Graph.Matrix.start first.out second.out
      for _ in [:Graph.Matrix.time xs.length ys.length] do
        expect (Graph.Matrix.cells m ≤ Graph.Matrix.space xs.length ys.length) "matrix peak"
        let some t := Graph.Matrix.step m | throw (IO.userError "matrix halted")
        m := t
      expect (m == Graph.Matrix.finish (Graph.Matrix.sym es xs ys) && (Graph.Matrix.step m).isNone) "matrix output"
      let U := (xs ++ ys).map BitVec.toNat
      let adj := URMSeparator.Build.graph Graph.names es
      for i in [:xs.length] do
        for j in [:ys.length] do
          let X := xs[i]!
          let Y := ys[j]!
          let s := (Graph.Matrix.sym es xs ys)[i*ys.length+j]!
          let want : Bool := (URMSeparator.VertexCut.Node.output X.toNat,
            URMSeparator.VertexCut.Node.input Y.toNat) ∈ URMSeparator.VertexCut.links adj U
          expect (s == want && s == (adj X.toNat Y.toNat || adj Y.toNat X.toNat)) "entry against links"
      tested := tested+1
      pairs := pairs+xs.length*ys.length
  -- A stack shorter than its partner stalls the read.
  expect ((Graph.Matrix.step ⟨Graph.Matrix.Mode.read, [true], [], []⟩).isNone &&
    (Graph.Matrix.step ⟨Graph.Matrix.Mode.read, [], [true], []⟩).isNone) "matrix stall"
  IO.println s!"PASS {tested} matrix passes with {pairs} symmetrized entries against links"

open URMBitRun.Graph in
def copiesRun (p r n : Nat) (input tail : Links.Tape) : IO Links.Tape := do
  let W := 2*(p+2)
  let steps := n*(1+(r+1)*(2*W+2)+r+1)+1
  let limit := W+r+2*(W*((r+1)*n))+3+2*tail.length
  expect (steps == Copies.time p r n && limit == Copies.space p r n + 2*tail.length) "copies budget"
  let mut s := Copies.start p r input tail
  for _ in [:steps] do
    expect (Copies.cells s ≤ limit) "copies peak exceeded"
    let some t := Copies.step s | throw (IO.userError "copies halted")
    s := t
  expect (s == Copies.finish p r s.out && (Copies.step s).isNone && Copies.cells s == limit)
    "copies restoration or final peak"
  return s.out

-- Feed the links output into the copy pass. Prepend the protected
-- terminals, then the free bridges with zero extra copies.
open URMBitRun.Graph URMSeparator.VertexCut in
def copiesTest : IO Unit := do
  let mut tested := 0
  let mut emitted := 0
  let mut stalled := 0
  for p in [:4] do
    for d in [:min 4 (2^p)+1] do
      let U := List.range d
      let xs := U.map (BitVec.ofNat p)
      let A := U.filter fun x => x%3 == 0
      let C := U.filter fun x => x%3 == 1
      let terminals := protectedArcs (fun _ _ => false) U A C
      let bridges := (free U A C).map bridge
      for mask in [:16] do
        let adj := fun (x y : Nat) => mask.testBit (2*(x%2)+y%2)
        let k := (links adj U).length
        let z := Links.eval (Links.time p d d k) (Links.start p xs xs (Links.grid adj xs xs))
        for r in [:4] do
          let suffix ← copiesRun p r k z.out []
          let saved ← copiesRun p r terminals.length (Links.flat p terminals.reverse) suffix
          let out ← copiesRun p 0 bridges.length (Links.flat p bridges.reverse) saved
          let want := network adj U A C r
          expect (out == Links.flat p want) "network arc order or multiplicity"
          tested := tested+1
          emitted := emitted+want.length
    -- An empty stack is a complete file. Every nonempty strict prefix
    -- of a single arc must stall before emitting its first copy.
    let arc := Links.arc p (BitVec.ofNat p 1) (BitVec.ofNat p 2)
    for k in [1:arc.length] do
      let mut s := Copies.start p 2 (arc.take k) []
      for _ in [:arc.length+1] do
        let some t := Copies.step s | break
        s := t
      expect (s.pc == .pop && s.clock == arc.length-k && s.input == [] && s.out == [] &&
        (Copies.step s).isNone) "truncated arc"
      stalled := stalled+1
  IO.println s!"PASS {tested} networks from three copy passes each, {emitted} arcs, exact steps and final peak, {stalled} stalls"

-- Exercise every directed relation on the two low-bit classes. Vary both
-- dictionary lengths independently, including empty and repeated names.
open URMBitRun.Graph URMSeparator.VertexCut in
def linksTest : IO Unit := do
  let mut tested := 0
  let mut emitted := 0
  let mut stalled := 0
  for p in [:4] do
    for d in [:4] do
      let xs := (List.range d).map fun i => BitVec.ofNat p (3*i+1)
      for e in [:4] do
        let ys := (List.range e).map fun i => BitVec.ofNat p (3*i+1)
        for mask in [:16] do
          let adj := fun (x y : Nat) => mask.testBit (2*(x%2)+y%2)
          let tab := Links.grid adj xs ys
          let mut want : List (Node × Node) := []
          for x in xs do
            for y in ys do
              if adj x.toNat y.toNat || adj y.toNat x.toNat then
                want := (.output x.toNat, .input y.toNat) :: want
          if d == e then
            expect (want.reverse == links adj (xs.map BitVec.toNat)) "square links"
          let steps := d*(e*(6*p+7)+6*p+8)+2+(4*p+8)*want.length
          expect (steps == Links.time p d e want.length) "links cost"
          let mut s := Links.start p xs ys tab
          let base := Links.cells s - tab.length
          let limit := Links.space p d e tab
          for _ in [:steps] do
            expect (Links.cells s ≤ limit && Links.cells s == base + s.tab.length + 2*s.out.length)
              "links peak or lost name cells"
            let some t := Links.step s | throw (IO.userError "links halted")
            s := t
          expect (s == Links.finish p xs ys (Links.flat p want) && (Links.step s).isNone &&
            Links.cells s ≤ limit) "links order or restoration"
          tested := tested+1
          emitted := emitted+want.length
    -- Leave the only table entry out. Both names must load before the stall.
    let x := BitVec.ofNat p 5
    let s := Links.eval (2*Links.move p) (Links.start p [x] [x] [])
    expect (s.pc == .read && (Links.step s).isNone) "short links table"
    stalled := stalled+1
    for k in [:p] do
      let short := (Dict.entry x).take k
      let a := Links.start p [x] [x] [true]
      let b := Links.eval k {a with t := {a.t with a := short}}
      expect (b.clock == p-k && b.t.a == [] && (Links.step b).isNone) "short links dictionary"
      stalled := stalled+1
      for side in [Links.Side.left, Links.Side.right] do
        let c := Links.eval k {s with pc := .cpop side, t := Links.T.putReg side s.t short}
        expect (c.clock == p-k && Links.T.reg side c.t == [] && (Links.step c).isNone) "short links copy"
        stalled := stalled+1
  IO.println s!"PASS {tested} links passes, {emitted} arcs, exact steps, peak and restoration, {stalled} stalls"

-- The search reads the adjacency only through its symmetric closure.
def dumpBags : URMSeparator.Bags → String
  | .empty => "null"
  | .bag s n l r => "[" ++ toString s ++ "," ++ toString n ++ "," ++
      dumpBags l ++ "," ++ dumpBags r ++ "]"

def congrTest : IO Unit := do
  let mut checked := 0
  for code in [:512] do
    let adj : Nat → Nat → Bool := fun x y => x < 4 && y < 4 && x ≠ y && code.testBit (x*4+y)
    let U := List.range 4
    let a := URMSeparator.Build.search (fun x y => adj x y || adj y x) U
    let b := URMSeparator.Build.search adj U
    expect (a.1 == b.1 && a.2.1 == b.2.1 && dumpBags a.2.2 == dumpBags b.2.2) "search_symmetric"
    checked := checked+1
  IO.println s!"PASS {checked} searches agree with their symmetrized oracle"

open URMBitRun.Graph URMSeparator VertexCut in
private def flowRun (p r : Nat) (es : List (Node × Node)) (bits src sink : Links.Tape) :
    IO (Option Links.Tape × Nat) := do
  let mut s := Port.State.ready (p+2) (Residual.Code.round bits src sink r)
  let limit := Residual.time p es.length r
  let mut ticks := 0
  -- Stop at the actual halt. The guard is a test timeout.
  while ticks ≤ min limit 5000000 do
    match Residual.step s with
    | some t =>
      s := t
      ticks := ticks+1
    | none =>
      let .ready c (.done yes side) := s | throw (IO.userError "incomplete residual run")
      let want := Flow.decideCut es .source .sink r
      expect (c == p+2 && yes == want.isSome &&
        side == Residual.words p (want.getD [])) "ordered reachable side"
      return (if yes then some side else none,ticks)
  throw (IO.userError "residual timeout")

open URMBitRun.Graph URMSeparator VertexCut in
private def residualTests : IO Unit := do
  let mut ticks := 0
  let mut casesRun := 0
  let mut accepted := 0
  let mut cutVertices := 0
  let mut configs := 0
  for p in [:4] do
    let mut c := Bridges.Clocks.start p
    for _ in [:2*p+4] do
      expect (Bridges.Clocks.cells c ≤ 8*p+17) "key peak"
      let some t := Bridges.Clocks.step c | throw (IO.userError "key halt")
      c := t
    expect (c == Bridges.Clocks.finish p && (Bridges.Clocks.step c).isNone) "initial words"
    let d := min 4 (2^p)
    let U := (List.range d).reverse.map (BitVec.ofNat p)
    for q in [:d+1] do
      for code in [:3^q] do
        let w : Terminals.Stack := (List.range q).map fun i =>
          match code / 3^i % 3 with
          | 0 => some true
          | 1 => some false
          | _ => none
        let mut s := Survivors.start p d (Dict.file U) w
        for _ in [:d*(3*p+4)+q+5] do
          expect (Survivors.cells s ≤ p+6*d+2*q+8*(d*p)+4) "survivor peak"
          let some t := Survivors.step s | throw (IO.userError "survivor halt")
          s := t
        expect (s == Survivors.finish p d w (Survivors.result U (U.take q) w) &&
          (Survivors.step s).isNone) "survivor output"
        let bank := s.out
        let V := Survivors.survivors U (U.take q) w
        let us := V.map BitVec.toNat
        let A := (Survivors.side (U.take q) w true).map BitVec.toNat
        let C := (Survivors.side (U.take q) w false).map BitVec.toNat
        let mut arcs : Bridges.Bank := ([],[])
        for (kind,bs,tape) in [(Bridges.Kind.inlet,bank.a,bank.left),
            (.outlet,bank.c,bank.right),(.through,bank.terminal,bank.live)] do
          let mut a := Bridges.start p bs tape arcs
          let cap := p+2*(bs.length*2*(p+2)+arcs.1.length+arcs.2.length)+6
          for _ in [:bs.length*(3*p+6)+1] do
            expect (Bridges.cells a ≤ cap) "bridge peak"
            let some t := Bridges.step kind a | throw (IO.userError "bridge halt")
            a := t
          expect (a == Bridges.finish p a.out && (Bridges.step kind a).isNone &&
            Bridges.cells a == cap) "bridge result"
          arcs := a.out
        let ts := Copies.terminals us A C
        let fs := (free us A C).map bridge
        expect (arcs == (Links.flat p ts.reverse,Links.flat p fs.reverse)) "wrong bridge order"
        let j := A.length+C.length+us.length
        let mut prog := Bridges.beginRun p bank.left bank.right bank.live bank.a bank.c bank.terminal
        for _ in [:j*(3*p+6)+5] do
          expect (Bridges.total prog ≤ p+4*j*(p+2)+6) "combined bridge peak"
          let some t := Bridges.dispatch prog | throw (IO.userError "bridge control halt")
          prog := t
        expect (prog == Bridges.endRun p arcs && (Bridges.dispatch prog).isNone &&
          Bridges.total prog == p+4*j*(p+2)+6) "combined bridges"
        configs := configs+1
        if p == 2 && q == 2 && code == 3 || q == d && code % 7 == 0 || code == 0 && q == 0 then
          let masks := if p == 2 && q == 2 && code == 3 then 64 else 2
          for mask in [:masks] do
            let adj := fun (x y : Nat) => decide (x < y) && mask.testBit (y*(y-1)/2+x)
            let n := (links adj us).length
            let z := Links.eval (Links.time p bank.n bank.m n)
              (Links.start p V V (Links.grid adj V V))
            for r in [:2] do
              let suffix ← copiesRun p r n z.out []
              let mid ← copiesRun p r ts.length arcs.1 suffix
              let bits ← copiesRun p 0 fs.length arcs.2 mid
              let es := network adj us A C r
              expect (bits == Links.flat p es) "wrong network bits"
              let (side,steps) ← flowRun p r es bits c.source c.sink
              ticks := ticks + steps
              casesRun := casesRun+1
              expect (side.isSome == Limits.cut adj (U.map BitVec.toNat)
                ((U.take q).map BitVec.toNat) w r) "guarded cut reply"
              if let some reached := side then
                accepted := accepted+1
                let n := reached.length / c.node
                let mut v := Recover.start p bank.twin reached bank.free
                let peak := p+2*(us.length*p+reached.length+us.length)+8
                for _ in [:us.length*(n*(3*p+6)+3*p+6)+3] do
                  expect (Recover.cells v ≤ peak) "recovery peak"
                  let some t := Recover.step v | throw (IO.userError "recovery halted")
                  v := t
                let some (del,f) := VertexCut.search adj us A C r | throw (IO.userError "no side")
                expect (v == Recover.finish p bank.twin reached v.out && (Recover.step v).isNone &&
                  Recover.cells v == peak && Recover.decode us v.out == del &&
                  v.out.map Prod.snd == us.map f) "recovery output"
                cutVertices := cutVertices+del.length
  expect (cutVertices > 0 && accepted > 0 && accepted < casesRun) "missing cut outcomes"
  IO.println s!"PASS {configs} assignments, {casesRun} cuts, {ticks} residual steps, {accepted} recoveries, {cutVertices} deletions"
  -- Two units require undoing the first unit on x→y. Include a
  -- self-loop, an antiparallel arc and repeated arcs separately.
  let x := Node.input 0
  let y := Node.output 0
  let u := Node.input 1
  let v := Node.output 1
  let hard := [(Node.source,x),(x,y),(y,Node.sink),(.source,u),(u,y),(x,v),(v,.sink)]
  for es in [hard, (x,x)::(y,x)::hard, hard ++ hard] do
    for r in [:5] do
      let _ ← flowRun 1 r es (Links.flat 1 es) (Links.node 1 .source) (Links.node 1 .sink)
  for k in [:7] do
    for d in [:21] do
      let mut s := Allowances.start k d
      let mut peak := Allowances.cells s
      for _ in [:3*k+2*min d (3*k+1)+4] do
        let some t := Allowances.step s | throw (IO.userError "early setup halt")
        peak := max peak (Allowances.cells t)
        s := t
      expect (s == Allowances.finish k d && peak == d+9*k+4 &&
        (Allowances.step s).isNone) "allowance setup"
  IO.println "PASS 147 branch tests, positions, allowances, peak and restoration"
  let mut launches := 0
  let mut offers := 0
  let mut steps := 0
  let mut successes := 0
  for mask in [0,1,5,7,37,63] do
    let U := (List.range 4).reverse.map (BitVec.ofNat 2)
    let es : List (Graph.Row 2 0) := U.flatMap fun x =>
      (U.filter fun y => x.toNat < y.toNat &&
        mask.testBit (y.toNat*(y.toNat-1)/2+x.toNat)).map fun y =>
          ((x,y),false,false,BitVec.ofNat 1 0)
    let adj := Build.graph Graph.names es
    let us := Reply.ids U
    for (k,q) in [(0,0),(0,1),(1,2),(1,3),(1,4)] do
      let W := us.take q
      let (count,answer) := TerminalSearch.run adj us W k
      let service := Client.controller (Client.prepare es U q)
      let mut s := Client.Control.ready (Limits.pack k (Terminals.start q)) []
      let mut calls := 0
      let mut n := 0
      let bound := 3*count+q+count*(Client.budget 2 U.length k+1)
      for _ in [:min 5000000 bound] do
        if let .ready v _ := s then
          calls := calls+Terminals.offers v.1
          if Client.ask v then launches := launches+1
        let some t := service s | break
        n := n+1
        s := t
      let .ready v tape := s | throw (IO.userError "unfinished cut")
      expect ((service s).isNone && n+2 ≤ bound && calls == count) "controller schedule"
      steps := steps+n
      offers := offers+calls
      for c in [none,some true,some false] do
        expect (v.2 c == Limits.bank k v.1.stack c) "counter after residual return"
      match answer with
      | none => expect (v.1 == ⟨.up,q,[]⟩ && tape.isEmpty) "controller exhaustion"
      | some (del,f) =>
        let some (del',g) := Limits.client adj us W k v.1.stack
          | throw (IO.userError "missing trial")
        expect (v.1.pc == .hit && del == del' && us.map f == us.map g &&
          !tape.isEmpty && tape == Client.side es U q v.1.stack (v.2 none).1) "saved side"
        successes := successes+1
  expect (launches > successes && successes > 0 && successes < 30) "controller coverage"
  IO.println s!"PASS 30 controllers, {offers} offers, {launches} launches, {successes} successes, {steps} total steps"
  let mut wins := 0
  let mut deleted := 0
  for mask in [0,1,5,7,37,72,128,576,1023] do
    let U := (List.range 5).map (BitVec.ofNat 3)
    let es : List (Graph.Row 3 0) := U.flatMap fun x =>
      (U.filter fun y => x.toNat < y.toNat &&
        mask.testBit (y.toNat*(y.toNat-1)/2+x.toNat)).map fun y =>
          ((x,y),false,false,BitVec.ofNat 1 0)
    let us := Reply.ids U
    let real := (TerminalSearch.run (Build.graph Graph.names es) us (us.take 4) 1).2
    let mut setup := Allowances.start 1 U.length
    for _ in [:Allowances.time 1 U.length] do
      let some t := Allowances.step setup | throw (IO.userError "short setup")
      setup := t
    expect (setup.pc == .done false) "expected split"
    let service := Client.controller (Client.prepare es U setup.positions)
    let mut s := Client.Control.ready (Allowances.controller setup) []
    for _ in [:10000000] do
      let some t := service s | break
      s := t
    let .ready v tape := s | throw (IO.userError "unfinished split")
    expect ((service s).isNone && (v.1.pc == .hit) == real.isSome) "split outcome"
    if let some (del,f) := real then
      let b := Reply.route U v.1.stack
      let V := Reply.ids (Reply.live U setup.positions v.1.stack)
      let Z := Reply.ids (Survivors.gone U (U.take setup.positions) v.1.stack)
      expect (b.gone == Dict.file (Z.map (BitVec.ofNat 3)) && b.z == Z.length) "first deletions"
      let mut u := Recover.start 3 b.twin tape b.free
      for _ in [:Recover.time 3 b.n (tape.length / 5)] do
        let some t := Recover.step u | throw (IO.userError "short recovery")
        u := t
      expect ((Recover.step u).isNone && Z ++ Recover.decode V u.out == del &&
        u.out.map Prod.snd == V.map f) "first separator columns"
      wins := wins+1
      deleted := deleted+del.length
  expect (wins > 0 && wins < 9 && deleted > 0) "nonleaf coverage"
  IO.println s!"PASS 9 nonleaf calls, {wins} recovered first answers, {deleted} total deletions"
  IO.println "PASS 15 rerouting, loop, antiparallel and repeated network decisions"

def main : IO Unit := do
  residualTests
  keyedTests
  serialTest
  actionTests
  cursorTest
  sweepTest
  matrixTest
  copiesTest
  linksTest
  terminalTests
  limitTests
  congrTest
  queryTest
  probeTests
  networkTests
  shapeTests
  trialFieldsTest
  lookupTest
  reuseTest
  let mut tests := 0
  for p in [:4] do
    for w in [:4] do
      for m in [:4] do
        for v in [:2^(min 8 (Packet.stride p w * m))] do
          packetTest p w m v [true,false,true]
          tests := tests+1
  IO.println s!"PASS {tests} packet round trips, all prefixes and last-bit truncations"
  for d in [:5] do
    for a in [:11] do
      clockTest d a
      if a > 0 then callTest d a
  IO.println "PASS 55 descending clocks, 50 two-step word restoration clients"
  let mut grids := 0
  for j in [:4] do
    for h in [:4] do
      for l in [:2^j+1] do
        for r in [:2^j+1] do
          gridTest j h l r
          grids := grids+1
  IO.println s!"PASS {grids} padded grids including empty operands, collisions and rejections"
  for d in [:6] do
    for j in [:3] do
      for h in [:3] do
        processTest d j h
  IO.println "PASS 54 packet-to-table synthetic clients, including empty jobs"
LEAN
cat > "$out/Columns.lean" <<'LEAN'
import URMPostorderGraphWrite
import URMPostorderGraphMachine
import URMPostorderGraphAdjacency
import URMPostorderGraphQuery
import URMPostorderGraphCursor
import URMPostorderGraphSweep
import URMPostorderGraphMatrix
import URMPostorderGraphLinks
import URMPostorderGraphRun
import URMPostorderGraphReslot
import URMPostorderTrialClose
open URMBitRun URMBitRun.Graph URMSeparator

def dump {p w : Nat} : Shape (Row p w) → String
  | .nil => "null"
  | .edge ((x,y),a,b,c) =>
    s!"[{x.toNat},{y.toNat},{a.toNat},{b.toNat},{c.toInt}]"
  | .fork l r => "[" ++ dump l ++ "," ++ dump r ++ "]"

def instructions {p w t : Nat} : Script.Code p w t → List (List Int) → List (List Int)
  | .leaf, tail => [0]::tail
  | .add x i d, tail => instructions d ([1,x,i.val]::tail)
  | .drop x i d, tail => instructions d ([2,x,i.val]::tail)
  | .edge e i j d, tail =>
    instructions d ([3,i.val,j.val,e.2.1.toNat,e.2.2.1.toNat,e.2.2.2.toInt]::tail)
  | .join l r, tail => instructions l (instructions r ([4]::tail))

def plain {t : Nat} : Script.Cmd t → List Int
  | .leaf => [0]
  | .one (.add i) => [1,i.val]
  | .one (.drop i) => [2,i.val]
  | .one (.edge i j a b w) => [3,i.val,j.val,a.toNat,b.toNat,w]
  | .join => [4]

def eraseNames : List Int → List Int
  | [op,_,i] => [op,i]
  | cmd => cmd

open URMBitRun.Trial in
def transfers {t : Nat} (w : Nat) (cs : List (Script.Cmd t)) : IO Nat := do
  let mut e : Script.Env t := (cs,[])
  let mut steps := 0
  for i in [:cs.length] do
    -- Vary the synthetic accumulator independently of the command.
    let x : Script.Table := match i%4 with
      | 0 => []
      | 1 => [[]]
      | 2 => [[false,true],[],[true]]
      | _ => [[true,false,true],[false]]
    let mut a := Close.start w e x
    let bound := Close.cells a
    for _ in [:Close.time w e x] do
      let some next := Close.step a | break
      a := next
      steps := steps+1
      unless Close.cells a ≤ bound do throw (IO.userError "close peak")
    e := Close.saved e x
    unless (Close.step a).isNone && a.1.code == Cursor.file w e.1 &&
        a.1.rev == [] && a.2 == Switch.finish e do
      throw (IO.userError "next command or switch")
  unless e.1 == [] && e.2.length == 1 do throw (IO.userError "root stack")
  return steps

def physical {p w t : Nat} (es : List (Row p w)) (tail : Packet.Bits)
    (d : Script.Code p w t) : IO String := do
  let N := (packet es).length
  let make : Clocks.Planner (Index.Aux Unit) := Index.route (fun _ => none)
  let mut a := Setup.ready es tail (Index.boot ())
  let mut n := 0
  for _ in [:Labels.time es.length p] do
    let some v := Setup.prep (Clocks.step make) a | break
    a := v
    n := n+1
    unless Process.used (Index.used (fun _ => 0)) a ≤ Index.limit N tail.length 0 do
      throw (IO.userError "index peak")
  unless a == Index.indexed es tail () && Index.vertices a == Build.labels names es do
    throw (IO.userError "label order or column restoration")
  let C := (Tape.file d).length
  let b := t+1
  let x := Index.init ()
  let cap := Clocks.space N tail.length C d.nodes b (Index.cost (fun _ => 0) x)
  -- Separate boundary fixture. No physical planner or event implementation.
  let mut s := Clocks.handoff es tail d x
  let mut k := 0
  for _ in [:Clocks.time N tail.length C b] do
    let some v := Setup.prep (Clocks.step make) s | break
    s := v
    k := k+1
    unless Process.used (Index.used (fun _ => 0)) s ≤ cap do
      throw (IO.userError "clock setup peak")
  unless s == Clocks.terminal tail d x && (Setup.prep (Clocks.step make) s).isNone &&
      Tape.view w t s.2.2.2.2.script == Script.emit d [] &&
      s.2.1.bits.all id && s.2.1.nodes == d.nodes do
    throw (IO.userError "clock setup or script")
  let j ← transfers w (Script.emit d [])
  -- Supply the five fields of this numbered tree. Charge the actual writer.
  let mut wr := Write.start d
  let budget := Write.budget w t d.nodes
  unless Write.time d ≤ budget do throw (IO.userError "write time")
  for _ in [:Write.time d] do
    let some v := Write.step wr | throw (IO.userError "short write")
    unless Write.cells v ≤ Write.cells wr+1 && Write.cells v ≤ 2*budget+1 do
      throw (IO.userError "write storage")
    wr := v
  unless wr == Write.finish d && (Write.step wr).isNone do throw (IO.userError "preorder")
  -- The serial pass turns the preorder file into the reverse script and
  -- the slot marks. No planner is consulted. The handoff state results.
  let N := (packet es).length
  let cap := Clocks.serial_space N tail.length (Tape.file d).length (t+1) 0
  let make : Clocks.Planner Unit := fun _ => none
  let mut u := Clocks.serial es tail d ()
  let mut q := 0
  for _ in [:Serial.time d] do
    unless Process.used (fun _ => 0) u ≤ cap do throw (IO.userError "serial peak")
    let some v := Clocks.step make u | throw (IO.userError "serial halt")
    u := v
    q := q+1
  unless u == Clocks.handoff es tail d () do throw (IO.userError "serial handoff")
  let pending := String.ofList (u.2.2.2.2.pending.map fun z =>
    match z with | none => 'n' | some b => if b then '1' else '0')
  -- Every ordered pair among the first three dictionary names is asked
  -- through the physical query pass. Both registers are restored.
  let ns := (Build.labels Graph.names es).take 3
  let mut qsteps := 0
  let mut qbits := ""
  for x in ns do
    for y in ns do
      let X := BitVec.ofNat p x
      let Y := BitVec.ofNat p y
      let hit := es.any fun e => e.1.1.toNat == x && e.1.2.toNat == y
      let mut z := Query.start es.length X Y (Graph.Probe.tape (Graph.columns es))
      for _ in [:Query.time es.length p] do
        unless Query.cells z ≤ Query.space es.length p do throw (IO.userError "query peak")
        let some v := Query.step z | throw (IO.userError "query halt")
        z := v
      unless z == Query.finish es.length X Y (Graph.Probe.tape (Graph.columns es)) hit &&
          (Query.step z).isNone do throw (IO.userError "query answer or restoration")
      qsteps := qsteps + Query.time es.length p
      qbits := qbits ++ (if hit then "1" else "0")
  -- The first three dictionary names are taken onto a register stack and
  -- given back in reverse order, one clock of p marks per move.
  let mut ds : List Nat := Build.labels Graph.names es
  let mut regs : List (BitVec p) := []
  let mut b : Cursor.Tape := []
  let mut csteps := 0
  let cap := p + 2*((Graph.Dict.file ((Build.labels Graph.names es).map (BitVec.ofNat p))).length) + 2
  for _ in (Build.labels Graph.names es).take 3 do
    let mut x := 0
    match ds with
    | y :: rest => x := y; ds := rest
    | [] => throw (IO.userError "short dictionary")
    let X := BitVec.ofNat p x
    let mut z := Cursor.start p (Graph.Dict.file (X :: ds.map (BitVec.ofNat p))) b
    for _ in [:Cursor.time p] do
      unless Cursor.cells z ≤ cap do throw (IO.userError "cursor peak")
      let some v := Cursor.step z | throw (IO.userError "cursor halt")
      z := v
    regs := X :: regs
    b := Graph.Dict.file regs
    unless z == Cursor.finish (Graph.Dict.file (ds.map (BitVec.ofNat p))) b && (Cursor.step z).isNone do
      throw (IO.userError "cursor take")
    csteps := csteps + Cursor.time p
  for _ in [:regs.length] do
    let mut x := BitVec.ofNat p 0
    match regs with
    | y :: rest => x := y; regs := rest
    | [] => throw (IO.userError "short registers")
    let mut z := Cursor.start p b (Graph.Dict.file (ds.map (BitVec.ofNat p)))
    for _ in [:Cursor.time p] do
      unless Cursor.cells z ≤ cap do throw (IO.userError "cursor peak")
      let some v := Cursor.step z | throw (IO.userError "cursor halt")
      z := v
    ds := x.toNat :: ds
    b := Graph.Dict.file regs
    unless z == Cursor.finish b (Graph.Dict.file (ds.map (BitVec.ofNat p))) && (Cursor.step z).isNone do
      throw (IO.userError "cursor give")
    csteps := csteps + Cursor.time p
  unless ds == Build.labels Graph.names es && b == [] do throw (IO.userError "cursor restoration")
  -- Every ordered pair among the first three dictionary names is enumerated
  -- by the physical sweep: each row loads its left name once, the right
  -- names are taken, asked and parked, then returned; the left dictionary
  -- is recalled at the end. The answers arrive row-major.
  let ns := (Build.labels Graph.names es).take 3
  let xs : List (BitVec p) := ns.map (BitVec.ofNat p)
  let sw := Sweep.table es xs xs
  let mut z := Sweep.start es.length xs xs (Graph.Probe.tape (Graph.columns es))
  let mut ssteps := 0
  for _ in [:Sweep.time ns.length ns.length p es.length] do
    unless Sweep.cells z ≤ Sweep.space es.length p ns.length ns.length do
      throw (IO.userError "sweep peak")
    let some v := Sweep.step z | throw (IO.userError "sweep halt")
    z := v
    ssteps := ssteps+1
  unless z == Sweep.finish es.length xs xs (Graph.Probe.tape (Graph.columns es)) sw.reverse &&
      (Sweep.step z).isNone do throw (IO.userError "sweep answers or restoration")
  let sbits := String.ofList (sw.map fun b => if b then '1' else '0')
  -- The second sweep asks every pair with the two endpoint columns paired
  -- the other way; the matrix pass keeps the disjunction of the two answer
  -- stacks in row-major order, the order in which links visits the pairs.
  let ts := Graph.Probe.tape (Graph.columns es)
  unless ts.map Prod.swap == Graph.Probe.tape (Graph.columns (es.map Graph.Matrix.swap)) do
    throw (IO.userError "transposed view")
  let sw' := Sweep.table (es.map Graph.Matrix.swap) xs xs
  let mut z2 := Sweep.start es.length xs xs (ts.map Prod.swap)
  let mut s2steps := 0
  for _ in [:Sweep.time ns.length ns.length p es.length] do
    unless Sweep.cells z2 ≤ Sweep.space es.length p ns.length ns.length + ns.length*ns.length do
      throw (IO.userError "second sweep peak")
    let some v := Sweep.step z2 | throw (IO.userError "second sweep halt")
    z2 := v
    s2steps := s2steps+1
  unless z2 == Sweep.finish es.length xs xs (ts.map Prod.swap) sw'.reverse && (Sweep.step z2).isNone do
    throw (IO.userError "second sweep answers or restoration")
  let mut y := Graph.Matrix.start z.out z2.out
  let mut msteps := 0
  for _ in [:Graph.Matrix.time ns.length ns.length] do
    unless Graph.Matrix.cells y ≤ Graph.Matrix.space ns.length ns.length do throw (IO.userError "matrix peak")
    let some v := Graph.Matrix.step y | throw (IO.userError "matrix halt")
    y := v
    msteps := msteps+1
  unless y == Graph.Matrix.finish (Graph.Matrix.sym es xs xs) && (Graph.Matrix.step y).isNone do
    throw (IO.userError "matrix output")
  let mbits := String.ofList (y.out.map fun b => if b then '1' else '0')
  -- Read the actual matrix output. The receipt preserves both bits of
  -- every cell, including the tags, with the last arc on top.
  let arcs := VertexCut.links (Build.graph Graph.names es) ns
  let mut l := Links.start p xs xs y.out
  let limit := Links.space p ns.length ns.length y.out
  let mut lsteps := 0
  for _ in [:Links.time p ns.length ns.length arcs.length] do
    unless Links.cells l ≤ limit do throw (IO.userError "links peak")
    let some v := Links.step l | throw (IO.userError "links halt")
    l := v
    lsteps := lsteps+1
  unless l == Links.finish p xs xs (Links.flat p arcs.reverse) && (Links.step l).isNone &&
      Links.cells l ≤ limit do throw (IO.userError "links output or restoration")
  let lbits := String.ofList (l.out.flatMap fun z => [if z.1 then '1' else '0', if z.2 then '1' else '0'])
  return s!"[{Index.vertices a},{n},{C},{k},{s.2.1.bits.length},{j},{q},\"{pending}\",{qsteps},\"{qbits}\",{csteps},{ssteps},\"{sbits}\",{msteps},\"{mbits}\",{lsteps},\"{lbits}\"]"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected binary lines")
  for line in ← IO.FS.lines file do
    let bits := line.toList.map (· == '1')
    let some s := Graph.parse bits | throw (IO.userError "reader failed")
    let es := Setup.decode s
    if packet es ++ s.1.input != bits || columns es != s.2.2.2.1 then
      throw (IO.userError "wire or column round trip failed")
    let a := Graph.group s
    let tail := String.ofList (a.tail.map fun b => if b then '1' else '0')
    let d := Slots.number Graph.names a.tree
    let script := instructions d []
    let audit ← physical es s.1.input d
    if instructions (Slots.reslot Graph.names d [] (fun _ => 0)) [] != script then
      throw (IO.userError "reslot")
    if (Script.emit d []).map plain != script.map eraseNames || d.nodes != script.length then
      throw (IO.userError "numbered instructions or length")
    IO.println s!"[{a.p},{a.w},\"{tail}\",{a.trials},{a.guess},{a.tree.width names},{dump a.tree},{script},{audit}]"
LEAN
cat > "$out/Group.lean" <<'LEAN'
import URMPostorderGrouping
open URMSeparator

abbrev Row := Nat × Nat × Nat

def dumpShape : Shape Row → String
  | .nil => "null"
  | .edge e => toString e.1
  | .fork l r => "[" ++ dumpShape l ++ "," ++ dumpShape r ++ "]"

def dumpBags : Bags → String
  | .empty => "null"
  | .bag s n l r => "[" ++ toString s ++ "," ++ toString n ++ "," ++
      dumpBags l ++ "," ++ dumpBags r ++ "]"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected graph file")
  for line in ← IO.FS.lines file do
    let mut es : List Row := []
    for pair in line.splitOn " " do
      if pair != "" then
        let [u,v] := pair.splitOn "," | throw (IO.userError "bad pair")
        es := (es.length,u.toNat!,v.toNat!) :: es
    es := es.reverse
    let f := fun (e : Row) => e.2
    let a := Build.search (Build.graph f es) (Build.labels f es)
    let q := Shape.assign f a.2.2 es
    IO.println s!"[{a.1},{a.2.1},{q.width f},{dumpBags a.2.2},{dumpShape q}]"
LEAN
check_lean "$out/Replay.log" --run "$out/Replay.lean" "$toolchain" "${modules[@]}"
check_lean "$out/Audit.log" "$out/Audit.lean"
check_lean "$out/Test.log" --run "$out/Test.lean"
cat > "$out/Separate.lean" <<'LEAN'
import URMPostorderGraphFirst
open URMBitRun.Graph URMSeparator

def check (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

def launches : IO Unit := do
  let mut casesRun := 0
  let mut ticks := 0
  for p in [:4] do
    let d := min 4 (2^p)
    let U := (List.range d).reverse.map (BitVec.ofNat p)
    let es : List (Row p 0) := U.flatMap fun x =>
      (U.filter fun y => x.toNat+1 == y.toNat || x == y).map fun y =>
        ((x,y),true,false,BitVec.ofNat 1 1)
    for q in [:d+1] do
      for code in [:3^q] do
        let s : Terminals.Stack := (List.range q).map fun i =>
          match code / 3^i % 3 with
          | 0 => some true
          | 1 => some false
          | _ => none
        let v := Reply.live U q s
        let a := Reply.terminals U q s true
        let c := Reply.terminals U q s false
        let l := (Weave.edges es v).length
        let t := (Copies.terminals (Reply.ids v) (Reply.ids a) (Reply.ids c)).length
        let f := (VertexCut.free (Reply.ids v) (Reply.ids a) (Reply.ids c)).length
        let r := code % 3
        let j := a.length+c.length+v.length
        let n := Survivors.time p d q+Weave.time p es.length v.length l+
          (j*(3*p+6)+5)+(2*p+4)+Capacity.time p r l t f+4
        let mut x := Preparation.start (Preparation.file es U) s r
        let mut peak := 0
        for _ in [:n] do
          peak := max peak (Preparation.cells x)
          let some y := Preparation.step x | throw (IO.userError "short preparation")
          x := y
        peak := max peak (Preparation.cells x)
        let .copy hold keys (.done arc bits bank budget) := x
          | throw (IO.userError "preparation not ready")
        let b := Survivors.result U (U.take q) s
        check ((Preparation.step x).isNone && peak ≤ Preparation.space p es.length d r &&
          n ≤ Preparation.time p es.length d r) "preparation bounds"
        check (hold.file keys.clock == Preparation.file es U && hold.base.choices == s &&
          hold.n == b.n && hold.m == b.m && hold.twin == b.twin && hold.base.free == b.free &&
          hold.base.z == b.z && hold.base.gone == b.gone) "changed retained tapes"
        check (arc == 2*(p+2) && keys.node == p+2 && keys.source == Links.node p .source &&
          keys.sink == Links.node p .sink && bank == r && budget == r &&
          bits == Links.flat p (Reply.arcs es U q s r)) "incorrect launch"
        casesRun := casesRun+1
        ticks := ticks+n
  IO.println s!"PASS {casesRun} integrated preparations, {ticks} exact steps, all peaks and retained tapes"

def packetRun {p w : Nat} (es : List (Row p w)) (tail : List Bool) :
    IO (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let U := Labels.labels es
  let d := U.length
  let x := Preparation.file es U
  let mut state := First.start (packet es ++ tail)
  let mut n := 0
  let mut offers := 0
  let mut runs := 0
  let mut ret := 0
  let mut erased := 0
  let mut resets := 0
  let mut launch : Option (Terminals.Stack × Nat) := none
  let mut selected : Option Terminals.Stack := none
  let bound := First.time (packet es).length p es.length d (First.trials es)
  for _ in [:min 12000000 bound+1] do
    match state with
    | .call _ (.search _ (.ready y v a)) =>
      check (x == y) "source changed at resumption"
      for c in [none,some true,some false] do
        check (v.2 c == Limits.bank 1 v.1.stack c) "unrestored allowance"
      offers := offers+Terminals.offers v.1
      if Client.ask v then
        check launch.isNone "two launches"
        launch := some (v.1.stack,(v.2 none).1)
        runs := runs+1
      if let some b := a then
        check (b == Attempt.receipt es U 4 v.1.stack (v.2 none).1) "bad recovery input"
        selected := some v.1.stack
    | .call _ (.search _ (.active _ (.clear _ _ _ _ j))) =>
      if j != Scratch.empty then erased := erased+1
    | .call _ (.search _ (.active _ (.done y s r o))) =>
      check (x == y && launch == some (s,r) && o == Attempt.result es U 4 s r) "dirty return"
      launch := none
      ret := ret+1
    | .call _ (.reset _ _ _ j) => if (Reset.step j).isSome then resets := resets+1
    | _ => pure ()
    let some next := First.step state | break
    n := n+1
    state := next
  let .call a (.done k y out) := state | throw (IO.userError "root did not halt")
  check (k == 1 && y == x && a == First.parked es tail && (First.step state).isNone &&
    n ≤ bound && ret == runs && launch.isNone && offers == First.trials es && resets > 0)
    "packet framing, count, cleanup or halt"
  if d ≤ 4 then
    check (out == .leaf && selected.isNone) "wrong leaf"
  else
    match (First.response es).2 with
    | none => check (out == .failed && selected.isNone) "expected failure"
    | some (del,f) =>
      let some s := selected | throw (IO.userError "missing choice")
      let .found z g count v bits := out | throw (IO.userError "missing answer")
      let V := Reply.live U 4 s
      let Z := Survivors.gone U (U.take 4) s
      check (z == Z.length && g == Dict.file Z && count == V.length && v == Dict.file V &&
        Reply.ids Z ++ Recover.decode (Reply.ids V) bits == del &&
        bits.map Prod.snd == (Reply.ids V).map f) "wrong ordered separator or side"
  return (n,offers,runs,erased,resets,if selected.isSome then 1 else 0)

def main : IO Unit := do
  launches
  let _ ← packetRun (p := 0) (w := 0) [] []
  let loop : Row 0 2 := ((0,0),true,false,5)
  let _ ← packetRun [loop,loop] [true,false,true]
  let mut total := 0
  let mut offers := 0
  let mut launches := 0
  let mut erased := 0
  let mut resets := 0
  let mut hits := 0
  for mask in [0,1,5,7,37,72,128,576,1023] do
    let U := (List.range 5).map (BitVec.ofNat 3)
    let es : List (Row 3 2) := U.flatMap fun x =>
      (U.filter fun y => x == y || (x.toNat < y.toNat &&
        mask.testBit (y.toNat*(y.toNat-1)/2+x.toNat))).map fun y =>
          ((x,y),x == y,x != y,BitVec.ofNat 3 (mask+x.toNat))
    let (n,c,r,e,b,h) ← packetRun es [false,true,true,false]
    total := total+n
    offers := offers+c
    launches := launches+r
    erased := erased+e
    resets := resets+b
    hits := hits+h
  check (hits > 0 && hits < 9 && launches > hits && offers > launches && erased > 0) "root coverage"
  IO.println s!"PASS 2 packet leaves and 9 nonleaves, nonleaf totals {total} steps, {offers} offers, {launches} launches and clean returns, {erased} scratch pops, {resets} reset pops, {hits} answers"
LEAN
check_lean "$out/Separate.log" --run "$out/Separate.lean"
cat > "$out/Writers.lean" <<'LEAN'
import URMPostorderGraphExpand
open URMBitRun.Graph URMSeparator

def check (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

-- Encode the five reference lists directly, including all nine unary counts.
def expected (p : Nat) (j : First.Fork) : Scatter.Bank :=
  let file := fun (x i : List Nat) => Scatter.File.mk (x.length+i.length) x.length i.length
    (Dict.file ((x++i).map (BitVec.ofNat p)))
  ⟨file j.bag [],file j.leftBorder j.leftInterior,file j.rightBorder j.rightInterior⟩

def writer (p k : Nat) (u z e : List Nat) (f : Nat → Bool) : IO Nat := do
  let v := u.filter fun x => decide (x ∉ z)
  let bits := v.map fun x => (decide (x ∈ e),f x)
  let want := expected p (First.fork u (3*k+1) (z++e) f)
  let ticks := Fan.time p k u.length v.length
  let mut s := Fan.start p k z.length (Dict.file (z.map (BitVec.ofNat p)))
    v.length (Dict.file (v.map (BitVec.ofNat p))) bits
  let mut credit := Fan.credit s
  check (credit ≤ Fan.space p k u.length && ticks ≤ Children.time p k u.length) "writer bound"
  for _ in [:ticks] do
    let some t := Fan.step s | throw (IO.userError "short write")
    let c := Fan.credit t
    check (c ≤ credit) "writer credit increased"
    credit := c
    s := t
  check (s == Fan.finish p k want && (Fan.step s).isNone) "wrong files, clocks or halt"
  return ticks

def synthetic : IO Unit := do
  let u : List Nat := [6,1,4,3,7,0,5,2]
  let mut count := 0
  let mut ticks := 0
  -- Zero or one deletion, at every position. Keep both possible side
  -- bits of an extra deletion. Initial deletions have no physical bit.
  for del in ([] :: u.map (fun x => [x])) do
    let z := (u.take 4).filter fun x => decide (x ∈ del)
    let e := (u.drop 4).filter fun x => decide (x ∈ del)
    for mask in [:256] do
      let f := fun x => mask.testBit x
      if z.any f then continue
      if [true,false].any (fun b => decide ((Build.slice del f b (u.take 4)).length > 2)) then
        continue
      let n ← writer 3 1 u z e f
      ticks := ticks+n
      count := count+1
  check (count == 864) "side-mask coverage"
  -- Synthetic repeated zero-width names exercise counters without data bits.
  let emptyWidth ← writer 0 1 [0,0,0,0,0] [] [] (fun _ => true)
  let a ← writer 3 2 u [6,1] [] (fun x => x.testBit 2)
  let b ← writer 4 2 (u++[12,9]) [] [2,12] (fun x => x.testBit 0)
  IO.println s!"PASS {count+3} synthetic writers including width zero, {ticks+emptyWidth+a+b} exact steps, all credits and counted files"

def expand {p : Nat} (k : Nat) (U : List (BitVec p)) (edges : List (Nat × Nat))
    (cuts : Option (List Nat × List Nat)) : IO (Nat × Nat) := do
  let es : List (Row p 2) := edges.map fun (x,y) =>
    ((BitVec.ofNat p x,BitVec.ofNat p y),false,true,BitVec.ofNat 3 (x+y))
  let x := Preparation.file es U
  let d := U.length
  let q := 3*k+1
  let u := Reply.ids U
  let ans := if d ≤ q then (0,none) else TerminalSearch.run (Build.graph names es) u (u.take q) k
  let bound := Expand.time p es.length d k ans.1
  let mut state := Expand.start k x
  let mut n := 0
  let mut spent := 0
  let mut want := 0
  let mut credit := Fan.space p k d
  for _ in [:min 20000000 bound+1] do
    match state with
    | .call (.done _ _ (.found z gone v live bits)) =>
      let a := Index.read p z gone
      let b := Recover.decode (Index.read p v live) bits
      check (cuts == some (a,b) && want == 0) "wrong initial or residual deletion"
      want := Fan.time p k d v+1
    | .write parked s =>
      let c := Fan.credit s
      check (parked == {x with clock := 0} && c ≤ credit &&
        parked.cells+c+2 ≤ Expand.space p es.length d k) "writer prefix or parked source"
      credit := c
      spent := spent+1
    | _ => pure ()
    let some t := Expand.step state | break
    n := n+1
    state := t
  let .done j y out := state | throw (IO.userError "expansion did not finish")
  check (j == k && y == x && (Expand.step state).isNone && n ≤ bound && spent == want &&
    j+y.cells+out.cells+2 ≤ Expand.space p es.length d k) "expansion exit or time"
  if d ≤ q then
    check (out == .leaf && want == 0 && cuts.isNone) "expected leaf"
  else
    match ans.2 with
    | none => check (out == .failed && want == 0 && cuts.isNone) "expected exhaustion"
    | some (del,f) =>
      let bank := expected p (First.fork u q del f)
      check (out == .fork bank && want > 0 && cuts.isSome) "wrong child files"
  return (n,spent-1)

def main : IO Unit := do
  synthetic
  let (l,_) ← expand 1 ([0] : List (BitVec 0)) [(0,0)] none
  let (r,_) ← expand 1 ([0,1,2,3,4] : List (BitVec 3))
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)] none
  let (s,i) ← expand 1 ([6,1,4,3,7,0,5,2] : List (BitVec 3))
    [(6,7),(7,4),(1,5),(0,3)] (some ([],[7]))
  -- At k=2 the first size-admissible assignment has a direct cross edge.
  -- The next deletes terminal 13 and must cut the path through 5.
  let (t,j) ← expand 2 ([10,2,14,1,7,8,13,5,4,11] : List (BitVec 4))
    [(10,13),(2,5),(5,7),(14,4),(11,8)] (some ([13],[5]))
  IO.println s!"PASS 4 expansions, leaf, exhaustion and two forks, {l+r+s+t} steps including {i+j} writer steps"
LEAN
check_lean "$out/Writers.log" -DwarningAsError=true --run "$out/Writers.lean"
cat > "$out/PlannerTest.lean" <<'LEAN'
import URMPostorderGraphUnpack
import URMPostorderGraphTrimmed
import URMPostorderGraphSerial
open URMBitRun.Graph URMSeparator

def check (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

-- Construct the expected sentinels, marks and bit pairs from the logical bags.
def frame (p : Nat) (fork : Bool) (names : List Nat) (out : Frame.Stack) : Frame.Stack :=
  let bits := (names.map (BitVec.ofNat p)).flatMap Dict.entry
  List.replicate names.length .mark ++ (bits.reverse.map Frame.Symbol.bit) ++ .stop fork::out

def encode (p : Nat) : Bags → Frame.Stack → Frame.Stack
  | .empty,s => s
  | .bag a _ .empty .empty,s => frame p false a s
  | .bag a _ l r,s => encode p r (encode p l (frame p true a s))

-- Direct assignment by looking back at all previous bags, without a live vector.
def order : Bags → List (Bool × List Nat)
  | .empty => []
  | .bag s _ .empty .empty => [(false,s)]
  | .bag s _ l r => (true,s)::(order l++order r)

def owners {p w : Nat} (es : List (Row p w)) (d : Bags) : Mask.Tape := Id.run do
  let mut prev : List (List Nat) := []
  let mut tape : Mask.Tape := []
  for (fork,xs) in order d do
    tape := .head fork::tape
    for e in es do
      let hit := fun s : List Nat => s.contains e.1.1.toNat && s.contains e.1.2.toNat
      tape := .row (hit xs && !prev.any hit)::tape
    prev := xs::prev
  return tape

def checkGroups {p w : Nat} (es : List (Row p w)) (tail : List Bool) (d : Bags)
    (j count len : Nat) (s : Planner.State) (refPlan : Plan) : IO Unit := do
  let m := es.length
  let visits := order d
  let mut expected := j + count*(p+1) + 2*m*p + 3
  for (_,xs) in visits do
    let h := xs.length
    let probe := h*(3*p+4)+3
    let scan := m*(2*p+2*probe+5)+m*p+m+3
    expected := expected + 2*h*(p+1)+3+scan
  expected := expected + 2*m+3 + visits.length*(2*m+3) + 3
  let some (.group start) := Allocate.step (.find s) | throw (IO.userError "missing handoff")
  let mut cur := start
  let mut n := 0
  let mut peak := Groups.cells start
  for _ in [:expected+1] do
    let some next := Groups.step cur | break
    check (Groups.cells next ≤ Groups.cells cur+1) "group growth"
    peak := max peak (Groups.cells next)
    n := n+1
    cur := next
  let .done r o := cur | throw (IO.userError "short group run")
  check ((Groups.step cur).isNone && n == expected && r == Release.start es tail &&
    o == owners es d && o.length == visits.length*(m+1) && len ≤ Volume.cap p count j &&
    n ≤ Allocate.extra j count m p) "ownership, time, stack volume or packet restoration"
  let some (.trim parked a) := Trimmed.step (.group (.group cur))
    | throw (IO.userError "trim handoff")
  let mut x := a
  let mut ticks := 0
  let expectedTrim := visits.length*(3*m+4)+(visits.filter Prod.fst).length+m*(m+1)+1
  for _ in [:expectedTrim+1] do
    let some y := Trim.step x | break
    check (Trim.cells y ≤ Trim.cells x+1 && Trim.cells y ≤ Trim.space es) "trim peak"
    ticks := ticks+1
    x := y
  let ⟨.done,[],[],file,false⟩ := x | throw (IO.userError "trim scratch")
  check (parked == r && ticks == expectedTrim && file == Trim.output es &&
    file.length == m*(m+1)/2+(m-1)) "trim time or address file"
  IO.println s!"PASS trim {ticks} steps, {file.length} symbols"
  let claimed := o.count (.row true)
  check (claimed == m) "claim count"
  let some result := Owners.planOf r o | throw (IO.userError "missing group plan")
  check (result.p == p && result.w == w && result.width == refPlan.width &&
    result.tail == tail && Serial.preorder result.tree == Serial.preorder refPlan.tree)
    "numbered plan of positional groups"
  IO.println s!"PASS groups {m} records, {visits.length} bags, {len} input symbols, {o.length} output symbols, {n} steps, peak {peak}"

def packetCase {p w : Nat} (es : List (Row p w)) (tail : List Bool)
    (nested retry resumeBad : Bool) : IO Unit := do
  let U := Labels.labels es
  let u := Build.labels names es
  let ans := Build.search (Build.graph names es) u
  let j := ans.2.1
  let bits := packet es
  let bound := Planner.time bits.length p es.length u.length j
  let mut s := Planner.start (bits ++ tail)
  let mut n := 0
  let mut starts := 0
  let mut resumes := 0
  let mut bad := false
  let mut cleared := 0
  let mut calls := 0
  let mut deepest := 0
  let mut depth := 0
  for _ in [:min 30000000 bound+1] do
    match s with
    | .search _ (.copy c (_, [.stop false]) x) =>
      starts := starts+1
      check (x == Frame.item U && c == Descent.context es starts && depth == 0) "root copy"
    | .search _ (.run _ (.call _ (.done ..))) => calls := calls+1
    | .search _ (.run _ (.clear _ _ (some _) w)) =>
      if (Agenda.erase w).isNone then
        depth := depth+1
        deepest := max deepest depth
    | .search _ (.run _ (.back _ m)) =>
      if !m.wait.isEmpty then
        resumes := resumes+1
        bad := bad || m.bad
        check (depth > 0) "unmatched return"
        depth := depth-1
    | .search _ (.clear _ _ (_::_)) => cleared := cleared+1
    | _ => pure ()
    let some t := Planner.step s | break
    n := n+1
    s := t
  let .search a (.done c x out) := s | throw (IO.userError "short or overlong planner trace")
  check ((Planner.step s).isNone && n ≤ bound && j == starts && depth == 0 &&
    a == First.parked es tail && c == Descent.context es j && x == Frame.item U &&
    out == encode p ans.2.2 [] && calls == j+2*resumes) "bag order, data, stack or guess"
  let some uPlan := Unpack.read s | throw (IO.userError "missing decoded plan")
  let some refPlan := plan (bits ++ tail) | throw (IO.userError "missing reference plan")
  check (uPlan.p == refPlan.p && uPlan.w == refPlan.w && uPlan.width == refPlan.width &&
    uPlan.tail == refPlan.tail && Serial.preorder uPlan.tree == Serial.preorder refPlan.tree)
    "numbered preorder from the bag log"
  checkGroups es tail ans.2.2 j u.length out.length s refPlan
  check ((!nested || deepest ≥ 2) && (!retry || j > 1) &&
    (!resumeBad || (bad && cleared > 0))) "missing nested call or failure path"
  IO.println s!"PASS planner d={u.length}, k={j}, {n} steps, {calls} calls, {resumes} reloads, depth {deepest}, {cleared} pops, sibling after failure {bad}"

def fixture (d : Nat) (edges : List (Nat × Nat)) : List (Row 4 2) :=
  -- Trailing loops fix dictionary order, independent of the test edges.
  (edges ++ (List.range d).map fun x => (x,x)).map fun (x,y) =>
    ((BitVec.ofNat 4 x,BitVec.ofNat 4 y),x == y,x != y,BitVec.ofNat 3 (x+2*y))

def main : IO Unit := do
  packetCase (p := 0) (w := 0) [] [] false false false
  packetCase (p := 0) (w := 2) [((0,0),true,false,5)] [true,false] false false false
  let tail := [false,true,false,true,true]
  packetCase (p := 2) (w := 3) [((2,1),true,false,11),((1,2),false,true,8),
    ((2,1),false,true,3),((2,1),true,false,11)] tail false false false
  packetCase (fixture 5 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]) tail false true false
  packetCase (fixture 8 [(0,4),(0,5),(1,6),(6,7)]) tail true false false
  packetCase (fixture 7 [(0,1),(0,4),(0,5),(1,4),(1,5),(4,5),(0,6)]) tail false true true
  -- Simple inputs in their own file order, with both endpoint orientations.
  let path : List (Nat × Nat) := [(4,3),(1,0),(2,1),(3,2)]
  let clique : List (Nat × Nat) :=
    [(0,1),(2,0),(2,1),(3,0),(3,1),(2,3),(4,0),(1,4),(2,4),(4,3)]
  for g in [path,clique] do
    let es : List (Row 3 2) := g.map fun (x,y) =>
      ((BitVec.ofNat 3 x,BitVec.ofNat 3 y),x == 1,y != 1,BitVec.ofNat 3 (x+2*y))
    packetCase es [true,false,true] false (g == clique) false
LEAN
check_lean "$out/PlannerTest.log" -DwarningAsError=true --run "$out/PlannerTest.lean"
cat > "$out/Residual.lean" <<'LEAN'
import URMPostorderGraphCut
open URMBitRun.Graph URMSeparator.VertexCut

def vertex (n : Nat) : Node :=
  if n == 0 then .source else if n == 1 then .sink else
  if n % 2 == 0 then .input ((n-2)/2) else .output ((n-2)/2)

def pairs : List Nat → List (Node × Node)
  | x::y::rest => (vertex x, vertex y) :: pairs rest
  | _ => []

def bit (x : Bool) := if x then "1" else "0"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected input file")
  for line in ← IO.FS.lines file do
    let p::r::ns := (line.splitOn " ").map String.toNat! | throw (IO.userError "short header")
    unless ns.length % 2 == 0 do throw (IO.userError "incomplete pair")
    let es := pairs ns
    let mut s := Residual.initial p r (Links.flat p es) (Links.node p .source) (Links.node p .sink)
    let mut n := 0
    for _ in [:min 5000000 (Residual.time p es.length r)+1] do
      let some t := Residual.step s | break
      n := n+1
      s := t
    let .ready c (.done yes tape) := s | throw (IO.userError "incomplete run")
    unless c == p+2 && (Residual.step s).isNone && n ≤ Residual.time p es.length r do
      throw (IO.userError "halt or time")
    let output := if tape.isEmpty then "-" else String.join (tape.map fun z => bit z.1 ++ bit z.2)
    let status := if yes then "yes" else "no"
    IO.println s!"{n} {status} {output}"
LEAN
python3 -B "$src/urm-residual-audit.py" > "$out/networks"
check_lean "$out/Residual.log" --run "$out/Residual.lean" "$out/networks" > "$out/cuts"
python3 -B "$src/urm-residual-audit.py" "$out/cuts" | tee "$out/residual-audit.log"
sha256sum -c "$out/sources.sha256"
python3 -B "$src/urm-column-audit.py" > "$out/packets"
check_lean "$out/Columns.log" --run "$out/Columns.lean" "$out/packets" > "$out/columns.jsonl"
python3 -B "$src/urm-column-audit.py" "$out/columns.jsonl" | tee "$out/column-audit.log"
python3 -B "$src/urm-group-audit.py" > "$out/edges"
check_lean "$out/groups.jsonl" --run "$out/Group.lean" "$out/edges" > /dev/null
test -s "$out/groups.jsonl"
# Run the independent (slower) signed-table check on these exact outputs.
echo "Group replay: python3 -B $src/urm-group-audit.py $out/groups.jsonl"

# Replay the post-search transitions on the same cases as Group.lean.
# The independent consumer compares raw tapes, costs and trimmed shapes.
cat > "$out/Ownership.lean" <<'LEAN'
import URMPostorderGraphAllocate
open URMBitRun.Graph URMSeparator

def frame (p : Nat) (fork : Bool) (s : List Nat) (t : Frame.Stack) : Frame.Stack :=
  Frame.save fork (Frame.item (s.map (BitVec.ofNat p))) t

def encode (p : Nat) : Bags → Frame.Stack → Frame.Stack
  | .empty,t => t
  | .bag s _ .empty .empty,t => frame p false s t
  | .bag s _ l r,t => encode p r (encode p l (frame p true s t))

def code : Mask.Symbol → Char
  | .row b => if b then '1' else '0'
  | .head b => if b then 'F' else 'L'

-- Carry the occurrence index in a five-bit payload, independent of orientation.
def dump {p : Nat} : Shape (Row p 4) → String
  | .nil => "null"
  | .edge e => toString e.2.2.2.toNat
  | .fork l r => "[" ++ dump l ++ "," ++ dump r ++ "]"

def runCase (edges : List (Nat × Nat)) : IO Unit := do
  let largest := edges.foldl (fun n e => max n (max e.1 e.2)) 0
  let p := if largest == 0 then 0 else largest.log2+1
  unless edges.length ≤ 32 do throw (IO.userError "short occurrence field")
  let es : List (Row p 4) := edges.zipIdx.map fun ((x,y),i) =>
    ((BitVec.ofNat p x,BitVec.ofNat p y),i%3 == 1,i%2 == 0,BitVec.ofNat 5 i)
  let labels := Build.labels names es
  let ans := Build.search (Build.graph names es) labels
  let t := encode p ans.2.2 []
  let tail := [true,true,false]
  let mut s := Groups.start es tail ans.2.1 t
  let mut n := 0
  let mut sample := Groups.cells s
  for _ in [:min 5000000 (Groups.time ans.2.1 labels.length es.length p t.length)+1] do
    let some y := Groups.step s | break
    n := n+1
    -- Avoid walking 257-bit columns to measure every transition in the observer.
    if p ≤ 8 || n % 1024 == 0 then
      unless Groups.cells y ≤ Groups.cells s+1 do throw (IO.userError "growth")
      sample := max sample (Groups.cells y)
    s := y
  let .done r o := s | throw (IO.userError "no grouped file")
  unless (Groups.step s).isNone && r == Release.start es tail do
    throw (IO.userError "packet stacks")
  let ([],[q]) := Owners.read es o | throw (IO.userError "shape")
  IO.println s!"[{p},{n},{sample},{t.length},\"{String.ofList (o.map code)}\",{dump q}]"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected graph file")
  for line in ← IO.FS.lines file do
    let mut edges := []
    for pair in line.splitOn " " do
      if pair != "" then
        let [x,y] := pair.splitOn "," | throw (IO.userError "bad pair")
        edges := (x.toNat!,y.toNat!)::edges
    runCase edges.reverse
LEAN
check_lean "$out/ownership.jsonl" -DwarningAsError=true --run "$out/Ownership.lean" "$out/edges" > /dev/null
python3 -B "$src/urm-owner-audit.py" "$out/groups.jsonl" "$out/ownership.jsonl" | tee "$out/ownership-audit.log"

# Replay raw occurrence stacks and prepared unary junction requests.
cat > "$out/Addresses.lean" <<'LEAN'
import URMPostorderGraphTrimmed
import URMPostorderGraphDress
import URMPostorderGraphEdits
open URMBitRun.Graph

def showFile (o : Trim.File) := String.ofList (o.map fun s => match s with
  | none => 'F'
  | some x => if x then '1' else '0')

def bits (o : List Bool) := String.ofList (o.map fun x => if x then '1' else '0')

def readBits (s : String) := if s == "-" then [] else s.toList.map (· == '1')

def trim (s : String) : IO Unit := do
  let t : Mask.Tape := s.toList.map fun x => match x with
    | 'L' => .head false
    | 'F' => .head true
    | _ => .row (x == '1')
  let mut cur := Trim.start t
  let mut n := 0
  for _ in [:100000] do
    let some u := Trim.step cur | break
    unless Trim.cells u ≤ Trim.cells cur+1 do throw (IO.userError "trim growth")
    cur := u
    n := n+1
  let ⟨.done,[],[],o,false⟩ := cur | throw (IO.userError "trim stacks")
  IO.println s!"[{n},\"{showFile o}\"]"

def slots (b : Nat) (req : List Bool) (d : Bool) (flags : List Bool) : IO Unit := do
  let init := Occupy.State.seed req b []
  let mut a := Edits.Stage.allot d flags {} init
  let mut n := 0
  for _ in [:Edits.limit flags.length (b-1)+1] do
    let some u := Edits.move a | break
    unless Edits.area u ≤ Edits.area a+1 do throw (IO.userError "edit growth")
    a := u
    n := n+1
  let .sweep ⟨.done,_,file,[],[],f⟩ := a | throw (IO.userError "edit stacks")
  let mut c := Dress.State.allot init flags.reverse [some false,some false,none,some true]
  let mut k := 0
  for _ in [:Dress.time flags.length (b-1)+1] do
    let some v := Dress.step d c | break
    unless Dress.cells v ≤ Dress.cells c+1 do throw (IO.userError "body growth")
    c := v
    k := k+1
  let .ask [] [] out := c | throw (IO.userError "body stacks")
  let tags := String.ofList (f.tags.map fun tag => match tag with
    | .edit x => if x then '1' else '0'
    | _ => '?')
  unless f.required.isEmpty && f.allowed.isEmpty && f.scores.isEmpty &&
      n ≤ Edits.limit flags.length (b-1) && k ≤ Dress.time flags.length (b-1) do
    throw (IO.userError "extra data or excessive time")
  IO.println s!"[{n},{k},\"{bits file}\",\"{bits f.slots}\",\"{tags}\",\"{showFile out}\"]"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected fixture file")
  for line in ← IO.FS.lines file do
    match line.splitOn " " with
    | ["T",s] => trim s
    | ["S",b,r,d,f] => slots b.toNat! (readBits r) (d == "1") (readBits f)
    | _ => throw (IO.userError "bad input")
LEAN
python3 -B "$src/urm-address-audit.py" "$out" > "$out/fixtures"
check_lean "$out/addresses.jsonl" -DwarningAsError=true --run "$out/Addresses.lean" "$out/fixtures" > /dev/null
python3 -B "$src/urm-address-audit.py" "$out" "$out/addresses.jsonl" | tee "$out/address-audit.log"

# Run both readers inside the worker, then test the saved-table probe.
cat > "$out/Events.lean" <<'LEAN'
import URMPostorderGraphAttended
import URMPostorderGraphSession
import URMPostorderGraphCounters
open URMBitRun URMBitRun.Trial URMBitRun.Graph URMBitRun.Graph.Script

def testCase (d : Code 1 2 1) (j h mode : Nat) : IO (Nat × Nat) := do
  let k := j+(j+h)
  let branch : Keyed.Branch 1 j := fun c l r i =>
    if mode == 0 || (mode == 1 && i == 0) || (mode == 2 && c == .one (.add 0)) then none
    else some (BitVec.ofNat j (i+l.length),[l.isEmpty,r.isEmpty != (i == 0)])
  let best : Keyed.Best := fun x y => if x == y then [false,false] else x
  let a := Keyed.rules best branch
  let f := Commit.handle (Dispatch.route (Attend.worker 2 h best branch))
  let D := d.nodes
  let C := (Tape.file d).length
  let cap := Dispatch.charge 1 j 2 D C (Attend.space 1 j h 2 D C)
  let bound := D*cycle k + D*2^k*Dispatch.delay j 2 C (Attend.time j h 2)
  let mut z := (Trial.start D k,Handoff.empty (β := Commit.Store Attend.State) d)
  let mut expected : Env 1 × Table := ((emit d [],[]),[])
  let mut n := 0
  let mut calls := 0
  for _ in [:bound+1] do
    unless Trial.live (Handoff.cells (Commit.bits Attend.cells)) z ≤ D+k+2+cap do
      throw (IO.userError "dispatch peak")
    let some y := Trial.drive f z | break
    if z.1.pc == .offer && y.1.pc == .borrow then
      expected := (jobs a).event j h (value y.1.bits) expected
      let some (.ready s) := y.2.data | throw (IO.userError "desk not mounted")
      unless y.2.script == Trial.Cursor.file 2 expected.1.1 && y.2.slots == 2 &&
          s == Commit.bank expected.1 expected.2 do throw (IO.userError "return banks")
      calls := calls+1
    z := y
    n := n+1
  let root := table a h d
  let some (.ready s) := z.2.data | throw (IO.userError "missing root")
  unless z.1 == Trial.start 0 k && (Trial.drive f z).isNone && n ≤ bound &&
      calls == D*2^k && expected == (([],[root]),[]) && s.saved == Switch.stash root &&
      (f ([],z.2)).1 do throw (IO.userError "dispatch exit")
  return (calls,n)

def main : IO Unit := do
  let mut total := 0
  for b in [:65] do
    let mut z := Counters.start b
    let mut n := 0
    for _ in [:Counters.time b+1] do
      unless Counters.cells z ≤ Counters.space b do throw (IO.userError "counter space")
      let some y := Counters.step z | break
      unless Counters.cells y ≤ Counters.cells z+2 do throw (IO.userError "counter growth")
      z := y
      n := n+1
    unless z == Counters.finish b && (Counters.step z).isNone && n ≤ Counters.time b do
      throw (IO.userError "counter outputs")
    total := total+n
  IO.println s!"65 gate widths in {total} steps"
  let d : Code 1 2 1 := .edge ((0,1),true,false,6) 0 1 (.add 7 1 (.add 5 0 .leaf))
  let ds : List (Code 1 2 1) := [.leaf,d,.drop 5 0 (.join d (.join .leaf d)),.join (.join d d) d]
  let mut count := 0
  let mut calls := 0
  let mut ticks := 0
  for j in [:3] do
    for h in [:3] do
      for mode in [:4] do
        for code in ds do
          let (c,t) ← testCase code j h mode
          count := count+1
          calls := calls+c
          ticks := ticks+t
  IO.println s!"{count} script runs, {calls} offers in {ticks} steps with the gate and both readers"
LEAN
check_lean "$out/Events.log" -DwarningAsError=true --run "$out/Events.lean"
cat > "$out/Replies.lean" <<'LEAN'
import URMPostorderGraphRespond
open URMBitRun URMBitRun.Graph URMBitRun.Graph.Script

def probe {j : Nat} (q : BitVec j) (v : Nat) (rows : List (Keyed.Entry j))
    (expected : List Bool) : IO Nat := do
  let x := rows.map Keyed.pack
  let s : Trial.Switch.Stack := [some (some true),some none,none]
  let mut y := Readout.start (Trial.Switch.stash x ++ s) (word q) v
  let bound := Readout.time v j (Trial.Switch.size x) rows.length
  let mut n := 0
  for _ in [:bound+1] do
    let some z := Readout.step y | break
    unless Readout.cells z ≤ Readout.cells y do throw (IO.userError "readout growth")
    y := z
    n := n+1
  unless y == Readout.finish s expected && n ≤ bound && (Readout.step y).isNone do
    throw (IO.userError "readout mismatch")
  return n

def main : IO Unit := do
  let choices : List (List Bool) := [[],[false],[true,false]]
  let mut count := 0
  let mut steps := 0
  for j in [:3] do
    let size := 2^j
    let radix := choices.length*size
    for k in [:4] do
      for code in [:radix^k] do
        let rows : List (Keyed.Entry j) := (List.range k).map fun i =>
          let digit := (code / radix^i) % radix
          (BitVec.ofNat j (digit % size),choices[digit / size]!)
        for z in [:size] do
          let q := BitVec.ofNat j z
          let hits := (rows.filter (fun e => e.1 == q)).map Prod.snd
          let v := code % 4
          let miss := List.replicate (v+1) false
          let first := hits.head?.elim miss (true :: ·)
          let merged := if hits.isEmpty then miss else true :: hits.flatten
          let ys := rows.foldr (Keyed.put (· ++ ·)) []
          steps := steps + (← probe q v rows first) + (← probe q v ys merged)
          count := count+2
  let d : Code 0 0 0 := .leaf
  let best : Keyed.Best := fun _ _ => [false]
  let branch : Keyed.Branch 0 1 := fun _ _ _ _ => some (1,[true])
  let x := table (Keyed.rules best branch) 1 d
  let c := Handoff.pack (σ := Unit) [true] (Commit.result (σ := Unit) 0 (([] : List (Cmd 0)),[x]) [])
  unless Readout.prepare c [true] 1 == some (Readout.start (Trial.Switch.stash x) [true] 1) &&
      Readout.answer best branch 1 1 1 d == [true,false] &&
      Readout.answer best branch 1 0 1 d == [false,false] do
    throw (IO.userError "root probe")
  let done : Respond.Phase Unit Unit → Option (Respond.Phase Unit Unit) := fun _ => none
  for hit in [false,true] do
    let mut u := Respond.State.play (.solve (Trial.start 0 3,c)) [hit] 1
    let bound := Respond.extra 1 3 1 1
    let mut n := 0
    for _ in [:bound+1] do
      let some z := Respond.step done u | break
      u := z
      n := n+1
    let .probe [true] r := u | throw (IO.userError "lost suffix or clocks")
    unless r == Readout.finish [] [hit,false] && n ≤ bound do
      throw (IO.userError "clock cleanup or readout")
  IO.println s!"{count} readouts in {steps} steps and two terminal handoffs"
LEAN
check_lean "$out/Replies.log" -DwarningAsError=true --run "$out/Replies.lean"
cat > "$out/Routed.lean" <<'LEAN'
import URMPostorderGraphRouted
open URMBitRun URMBitRun.Graph

def check {p w : Nat} (es : List (Row p w)) (tail : Trial.Word) : IO Unit := do
  let d := tree es
  let r := Release.start es tail
  let mut stage := Handoff.Stage.masks r (Owners.output es)
  let mut ticks := 0
  let mut actual := 0
  let budget := Pipeline.time es (Routed.time es)
  let peak := Pipeline.space es tail (Routed.space es tail)
  for _ in [:budget+1] do
    unless Handoff.charge Routed.writer stage ≤ peak do throw (IO.userError "routing peak")
    let some z := Routed.writer.move stage | break
    match stage, z with
    | .work (.route _), .work (.route _) => actual := actual+1
    | _, _ => pure ()
    stage := z
    ticks := ticks+1
  let .done saved o := stage | throw (IO.userError "incomplete writer")
  unless ticks ≤ budget && saved == r && o == Serial.preorder d &&
      actual == Routed.time es && (Routed.writer.move stage).isNone do
    throw (IO.userError "writer time, file or restoration")
  let mut s : Serial.State := ⟨.head,o,[],[],0⟩
  let mut moves := 0
  for _ in [:Serial.time d+1] do
    let some z := Serial.step s | break
    s := z
    moves := moves+1
  unless s == Serial.finish d && moves == Serial.time d do throw (IO.userError "serial transfer")
  let out := String.ofList (s.out.map fun x => x.elim 'n' fun b => if b then '1' else '0')
  IO.println s!"[{s.slots},{actual},{moves},\"{out}\"]"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected packet input")
  for line in ← IO.FS.lines file do
    let some s := Graph.parse (line.toList.map (· == '1')) | throw (IO.userError "reader")
    check (Setup.decode s) s.1.input
LEAN
python3 -B "$src/urm-routed-audit.py" > "$out/routed.input"
check_lean "$out/routed.jsonl" -DwarningAsError=true --run "$out/Routed.lean" "$out/routed.input" > /dev/null
python3 -B "$src/urm-routed-audit.py" "$out/columns.jsonl" "$out/routed.jsonl" | tee "$out/routed-audit.log"

# Count weight and node marks and run the terminal zero-key probe.
cat > "$out/RulerTest.lean" <<'LEAN'
import URMPostorderGraphZeroProbe
open URMBitRun URMBitRun.Graph URMBitRun.Graph.Script

def watch (x : Process.Phase Unit) (d w : Nat) : IO Unit := do
  let g := Process.step () (fun _ => none) (fun a => (true,a))
  let mut a : Meters.State Unit := ⟨x,0,0⟩
  for _ in [:2000] do
    let some b := Meters.step g a | break
    a := b
  unless a.d == d && a.w == w && (Meters.step g a).isNone do
    throw (IO.userError "reply observers")

def main : IO Unit := do
  for w in [:9] do
    let src := Packet.file 3 w 0 []
    watch (.input (Packet.start (src ++ [true,false]))) 0 w
  for d in [:5] do
    for k in [:7] do
      watch (.solve (Trial.start d k,())) d 0
  let mut count := 0
  let mut total := 0
  for t in [:3] do
    let b := t+1
    let j := Width.key b
    let h := Width.proposal b
    let k := j+j+h
    for d in [:3] do
      for w in [:3] do
        let v := w+1+(d+1)*(k+h*d+2)
        for hit in [false,true] do
          let row := List.replicate j (!hit) ++ List.replicate v true
          let c := Respond.desk Unit Unit [false,true] w t [row]
          let endRun : Respond.Phase Unit Unit → Option (Respond.Phase Unit Unit) := fun _ => none
          let mut a := ZeroProbe.State.play ⟨.solve (Trial.start 0 k,c),d,w⟩
          let bound := 2 + Ruler.time b d + Readout.time v j (row.length+1) 1
          let mut n := 0
          for _ in [:bound+1] do
            let some z := ZeroProbe.step endRun a | break
            a := z
            n := n+1
          let .emit [false,true] r := a | throw (IO.userError "zero probe suffix")
          unless r == Readout.finish [] (List.replicate (v+1) hit) && n ≤ bound do
            throw (IO.userError "zero probe width, query or time")
          count := count+1
          total := total+n
  IO.println s!"44 meter traces, {count} zero-key probes in {total} steps"
LEAN
check_lean "$out/RulerTest.log" -DwarningAsError=true --run "$out/RulerTest.lean"
cat > "$out/OrdinalTest.lean" <<'LEAN'
import URMPostorderGraphOrdinal
open URMBitRun URMBitRun.Graph URMBitRun.Graph.Script

def codec : Typed.Codec (BitVec 2) Bool 2 := ⟨id,fun v => [v],fun _ _ e => e⟩
def fmt : Ordinal.Format codec 1 :=
  ⟨some,List.head?,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def main : IO Unit := do
  let mut cases := 0
  let mut probes := 0
  let mut terms := 0
  for n in [:4] do
    for i in [:8^n] do
      let xs : Typed.Rows (BitVec 2) Bool := (List.range n).map fun j =>
        let z := i / 8^j
        (BitVec.ofNat 2 (z%4),decide (z%8 ≥ 4))
      let a : Typed.Algebra (BitVec 2) Bool 0 :=
        ⟨fun x y => x && !y,fun x y => !x || y,xs,
          fun _ k => [(k,true),(k+1,false),(k,false)],
          fun k l => if k == l then [] else [(l,false),(k,true)]⟩
      let b := Ordinal.best fmt a
      let f := Ordinal.branch fmt a
      let left : Code 0 0 0 := .add 1 0 .leaf
      let right : Code 0 0 0 := .drop 1 0 left
      let ds := [URMSeparator.Slots.Tree.leaf,left,right,.join left right]
      unless (List.range 4).filterMap (f .leaf [] []) == xs.map (Typed.encode codec) do
        throw (IO.userError "branch order")
      for d in ds do
        let ys := Typed.solve a d
        unless table (Keyed.rules b f) 2 d == ys.map (Typed.row codec) do
          throw (IO.userError "ordered table")
        for q in [:4] do
          let k := BitVec.ofNat 2 q
          let expected := match Typed.probe k ys with
            | some v => [true,v]
            | none => [false,false]
          unless Readout.answer b f 2 k 1 d == expected do
            throw (IO.userError "typed answer")
          probes := probes+1
        terms := terms+ys.length
        cases := cases+1
  IO.println s!"{cases} typed tables with {terms} rows and {probes} probes"
LEAN
check_lean "$out/OrdinalTest.log" -DwarningAsError=true --run "$out/OrdinalTest.lean"
cat > "$out/Labels.lean" <<'LEAN'
import URMPostorderGraphLabelFile
open URMBitRun URMBitRun.Graph URMSeparator

def check (p m : Nat) (xs : List Nat) : IO (Nat × Nat) := do
  let es : List (Row p 1) := (List.range m).map fun i =>
    ((BitVec.ofNat p (2*i+1),BitVec.ofNat p (i+1)),true,false,0)
  let q := Shape.chain xs
  let l := Trim.code q
  let rs := xs.map (Trim.row es)
  let mut y := LabelFile.start p l (LabelFile.bank es)
  let bound := 2*m*p+2*l.length+(xs.sum+xs.length)*(3*p+2)+xs.length+4
  let mut n := 0
  for _ in [:bound+1] do
    unless LabelFile.cells y ≤ LabelFile.space m p xs.length l do
      throw (IO.userError "paired endpoint storage")
    let some next := LabelFile.step y | break
    y := next
    n := n+1
  let expected := rs.flatMap fun e => [(names e).1,(names e).2]
  unless y == LabelFile.finish p xs.length l (LabelFile.bank es) (LabelFile.bank rs) &&
      LabelFile.decode p y.count y.out == expected && n == bound do
    throw (IO.userError "endpoint order, decoding, restoration or time")
  if xs.isEmpty then return (n,0)
  let r : Trim.File := [none,some true,some false,some false]
  let mut z := Slice.start (l ++ r)
  let mut k := 0
  for _ in [:2*l.length+3] do
    unless Slice.cells z ≤ 3*l.length+r.length+5 do throw (IO.userError "split peak")
    let some next := Slice.step z | break
    z := next
    k := k+1
  unless z == Slice.State.done l r && k == 2*l.length+2 do throw (IO.userError "split")
  return (n,k)

def main : IO Unit := do
  let mut count := 0
  let mut labels := 0
  let mut splits := 0
  let mut splitSteps := 0
  for p in [:5] do
    for m in [:5] do
      for n in [:5] do
        for i in [:m^n] do
          let xs := (List.range n).map fun k => i / m^k % m
          let (a,b) ← check p m xs
          count := count+1
          labels := labels+a
          if b > 0 then splits := splits+1
          splitSteps := splitSteps+b
  IO.println s!"{count} paired endpoint runs in {labels} steps, {splits} splits in {splitSteps} steps"
LEAN
check_lean "$out/Labels.log" -DwarningAsError=true --run "$out/Labels.lean"
cat > "$out/Banks.lean" <<'LEAN'
import URMPostorderGraphJunction
open URMBitRun URMBitRun.Graph URMSeparator

def wordsOf (p n i : Nat) : List (BitVec p) :=
  (List.range n).map fun j => BitVec.ofNat p (i / (2^p)^j)

def ticks (p n d : Nat) := n*(3*p+d*(3*p+4)+8)+3

def selectors {p : Nat} (xs ys : List (BitVec p)) : IO (Nat × Nat) := do
  let j := xs.map BitVec.toNat
  let d := ys.map BitVec.toNat
  let expected := j.map fun x => !(d.contains x)
  let start := Selector.start xs ys
  let mut s := start
  let time := ticks p xs.length ys.length
  let mut n := 0
  for _ in [:time+1] do
    unless Selector.credit s ≤ Selector.space p xs.length ys.length do
      throw (IO.userError "selector space")
    let some z := Selector.step s | break
    unless Selector.credit z ≤ Selector.credit s do throw (IO.userError "selector growth")
    s := z
    n := n+1
  let stop := {start with pc := Selector.Mode.done, out := expected}
  unless s == stop && n == time && (Selector.step s).isNone do
    throw (IO.userError "selector flags, counters, restoration or duration")
  let r : Slots.Map 4 := fun x => ⟨(3*x+1)%5,Nat.mod_lt _ (by decide)⟩
  let u := (Directory.file j r).rev
  let f : Write.Fields := ⟨[.pair true,.arc],[true,false],[false],[true],[false,true]⟩
  let selected := j.filter fun x => !(d.contains x)
  let slots := selected.reverse.flatMap fun x => Packet.unary ((3*x+1)%5)
  let mut total := 0
  for drop in [false,true] do
    let g := {f with tags := List.replicate selected.length (.edit drop) ++ f.tags,
                     slots := slots ++ f.slots}
    let goal := Selector.Work.edit {stop with out := []} ⟨.done,drop,u,[],[],g⟩
    let mut a := Selector.Work.test drop u f start
    let budget := Selector.duration p xs.length ys.length 4
    let mut k := 0
    for _ in [:budget+1] do
      unless Selector.area a ≤ Selector.limit p xs.length ys.length 4 f do
        throw (IO.userError "combined edit peak")
      let some z := Selector.move a | break
      a := z
      k := k+1
    unless a == goal && k == time+2*u.length+j.length+3 && k ≤ budget &&
        (Selector.move a).isNone && g == Directory.edits 4 drop (Directory.file j r) d f do
      throw (IO.userError "combined edit order, restoration, data or time")
    total := total+k
  return (n,total)

def joinCheck {p : Nat} (d : List (BitVec p)) (a b : List (Row p 0)) : IO Nat := do
  let xs := Labels.labels (a++b)
  let l := Labels.labels a
  let r := Labels.labels b
  let left := a.flatMap fun e => [(names e).1,(names e).2]
  let right := b.flatMap fun e => [(names e).1,(names e).2]
  let expected := (Shape.junction (d.map BitVec.toNat) left right).map (BitVec.ofNat p)
  let mut s := Junction.start xs d l r
  let n := xs.length
  let time := ticks p n d.length+ticks p n l.length+ticks p n r.length+
    n*(2*p+3)+expected.length*p+5
  let mut k := 0
  for _ in [:time+1] do
    unless Junction.cells s ≤ Junction.space p n d.length l.length r.length do
      throw (IO.userError "junction peak")
    let some z := Junction.step s | break
    s := z
    k := k+1
  unless s == Junction.finish expected d l r && k == time && (Junction.step s).isNone do
    throw (IO.userError "junction order, time or directory restoration")
  return k

def main : IO Unit := do
  let mut pairs := 0
  let mut probes := 0
  let mut edits := 0
  let mut forks := 0
  let mut steps := 0
  for p in [:3] do
    let radix := 2^p
    for n in [:4] do
      for i in [:radix^n] do
        for m in [:3] do
          for j in [:radix^m] do
            let (a,b) ← selectors (wordsOf p n i) (wordsOf p m j)
            pairs := pairs+1
            probes := probes+a
            edits := edits+b
    for n in [:3] do
      for i in [:radix^(2*n)] do
        let rows : List (Row p 0) := (List.range n).map fun j =>
          ((BitVec.ofNat p (i / radix^(2*j)),BitVec.ofNat p (i / radix^(2*j+1))),false,true,0)
        for k in [:n+1] do
          for d in [] :: ((List.range radix).map fun x => [BitVec.ofNat p x]) do
            steps := steps + (← joinCheck d (rows.take k) (rows.drop k))
            forks := forks+1
  let a : List (Row 9 0) := [((300,7),false,true,0),((7,9),true,false,1)]
  let b : List (Row 9 0) := [((8,300),false,false,1),((7,511),false,true,0)]
  let d : List (BitVec 9) := [511,9,9,256]
  let wide ← joinCheck d a b
  IO.println s!"{pairs} selectors in {probes} steps, {2*pairs} linked edits in {edits} steps"
  IO.println s!"{forks+1} junctions in {steps+wide} steps"
LEAN
check_lean "$out/Banks.log" -DwarningAsError=true --run "$out/Banks.lean"
cat > "$out/SpliceTest.lean" <<'LEAN'
import URMPostorderGraphSplice
open URMBitRun URMBitRun.Graph URMBitRun.Graph.Script

def compete : Keyed.Best := fun x y => List.zipWith (fun a b => a && !b) x y

def trial {j : Nat} (v : Nat) (rows : List (Keyed.Entry j)) (z : Keyed.Entry j) : IO Nat := do
  let old := rows.map Keyed.pack
  let mut s := Splice.start (Trial.Lookup.encode old) (word z.1) z.2
  let cap := Splice.space j v
  let bound := Splice.time j v
  let skipped := rows.takeWhile fun x => x.1 != z.1
  let hit := decide (skipped.length < rows.length)
  let cost := skipped.length*(4*j+3*v+5) + (if hit then 5*j+3*v+8 else j+v+4)
  let mut n := 0
  let mut calls := 0
  unless Splice.cells s ≤ cap do throw (IO.userError "initial size")
  for _ in [:bound+1] do
    if s.pc == .compete then
      calls := calls+1
      unless s.payload == z.2 && rows[skipped.length]? == some (z.1,s.row) do
        throw (IO.userError "competition argument order")
    let some t := Splice.step compete s | break
    unless Splice.cells t ≤ cap && Splice.cells t ≤ Splice.cells s + 2 do
      throw (IO.userError "splice storage")
    n := n+1
    s := t
  let expected := (Keyed.put compete z rows).map Keyed.pack
  unless expected == Keyed.insert j compete (Keyed.pack z) old &&
      s == Splice.finish (Trial.Lookup.encode expected) && (Splice.step compete s).isNone &&
      calls == (if hit then 1 else 0) && n == cost && n ≤ bound do
    throw (IO.userError s!"splice mismatch for {j} {v} {old} {Keyed.pack z}, steps {n}/{cost}")
  return n

def main : IO Unit := do
  let mut count := 0
  let mut repeated := 0
  let mut hits := 0
  let mut steps := 0
  for j in [:3] do
    for v in [:3] do
      let radix := 2^j * 2^v
      let entry : Nat → Keyed.Entry j := fun x =>
        (BitVec.ofNat j x, word (BitVec.ofNat v (x / 2^j)))
      for k in [:3] do
        for code in [:radix^k] do
          let rows := (List.range k).map fun i => entry ((code / radix^i) % radix)
          let dup := decide ((rows.map Prod.fst).eraseDups.length < k)
          for i in [:radix] do
            let z := entry i
            steps := steps + (← trial v rows z)
            count := count+1
            if dup then repeated := repeated+1
            if rows.any (fun x => x.1 == z.1) then hits := hits+1
  IO.println s!"{count} insertions, {repeated} on repeated keys, {hits} hits, {steps} steps"
LEAN
check_lean "$out/SpliceTest.log" -DwarningAsError=true --run "$out/SpliceTest.lean"
cat > "$out/Guards.lean" <<'LEAN'
import URMPostorderGraphFeasible
import URMPostorderGraphRival
open URMBitRun URMBitRun.Graph URMBitRun.Graph.Script

-- The oracle uses the original endpoints and unencoded Int weights.
structure E where
  x : Nat
  y : Nat
  req : Bool
  allow : Bool
  cost : Int
  deriving BEq

def wire (e : E) : Row 4 104 :=
  ((BitVec.ofNat 4 e.x,BitVec.ofNat 4 e.y),e.req,e.allow,BitVec.ofInt 105 e.cost)

def samples : List (List E) := Id.run do
  let mut data : List (List E) := [[]]
  for k in [:64] do
    for c in [0,3] do
      let a : E := ⟨0,1,k.testBit 0,k.testBit 1,-7⟩
      let b : E := ⟨2,1,k.testBit 2,k.testBit 3,0⟩
      let d : E := ⟨2,c,k.testBit 4,k.testBit 5,-7⟩
      data := [a,b,d] :: data
  let r : E := ⟨1,0,true,true,-(2^100)⟩
  let s : E := ⟨2,3,true,true,2^100⟩
  let x : E := ⟨2,1,false,true,0⟩
  let y : E := ⟨3,0,false,true,0⟩
  let z : E := ⟨15,15,true,true,1⟩
  return data ++ [[r],[r,s],[r,r],[x,x],[z],[{z with req := false}],
    [{r with allow := false}],[r,{r with x := 0, y := 1}],
    [r,x,s,y],[{r with req := false, cost := 0},x,{s with req := false, cost := 0},y],
    [r,s,x,y,⟨4,5,true,true,-1⟩,⟨6,7,false,true,0⟩]]

def main : IO Unit := do
  let mut files := 0
  let mut subsets := 0
  let mut valid := 0
  let mut absent := 0
  let mut ties := 0
  let mut negative := 0
  let mut joins := 0
  let mut rivals := 0
  let mut pairs := 0
  for xs in samples do
    let es := xs.map wire
    let d := tree es
    let mut best : Option Int := none
    let mut count := 0
    for m in [:2^xs.length] do
      let selected := (List.range xs.length).filterMap fun i =>
        if m.testBit i then xs[i]? else none
      -- A record predicate selects all equal occurrences together.
      if xs.filter (fun e => selected.contains e) != selected then continue
      let chosen := selected.map wire
      let got := Degree.run (fun e => chosen.contains e) d
      let endpoints := selected.flatMap fun e => [e.x,e.y]
      let legal := xs.all (fun e => !e.req || selected.contains e) &&
        selected.all (fun e => e.allow) && endpoints.eraseDups.length == endpoints.length
      let sum := selected.foldl (fun z e => z+e.cost) (0 : Int)
      unless got.ok == legal && got.total == sum &&
          (List.finRange (width es+1)).all (fun i => got.load i == 0) do
        throw (IO.userError s!"degree or signed score on file {files}, subset {m}")
      for n in [:2^xs.length] do
        let other := (List.range xs.length).filterMap fun i =>
          if n.testBit i then xs[i]? else none
        if xs.filter (fun e => other.contains e) != other then continue
        let opposite := other.map wire
        let cover := other.flatMap fun e => [e.x,e.y]
        let same := (List.range 16).all fun i => endpoints.count i == cover.count i
        let f := fun e => chosen.contains e
        let g := fun e => opposite.contains e
        unless Rival.same f g d == same && Rival.agree f g d == (selected == other) do
          throw (IO.userError "comparison with unmasked rival")
        pairs := pairs+1
        if legal && same && selected != other then rivals := rivals+1
      subsets := subsets+1
      if legal then
        valid := valid+1
        if sum < 0 then negative := negative+1
        if best.isNone || best.getD sum < sum then
          best := some sum
          count := 1
        else if best == some sum then
          count := count+1
    let want := best.isSome
    if !want then absent := absent+1
    if count > 1 then ties := ties+1
    let t := width es
    let a := Feasible.algebra t
    let tab := Typed.solve a d
    unless Feasible.accepts es == want && tab == (if want then [(0,())] else []) do
      throw (IO.userError s!"ordinary feasibility on file {files}")
    -- One ordinal is enough. Test padded keys and both reply branches
    -- without materializing the full trial grid.
    let v := if es.length < 2 then PacketReply.field es else 3
    let fmt := Feasible.format t v
    let b := Ordinal.best fmt a
    let f := Ordinal.branch fmt a
    unless Readout.answer b f 0 (Ruler.query (t+1)) v d == (want :: List.replicate v false) do
      throw (IO.userError s!"padded reply on file {files}")
    joins := joins + ((emit d []).filter (· == .join)).length
    files := files+1
  unless rivals > 0 && absent > 0 && ties > 0 && negative > 0 && joins > 0 do
    throw (IO.userError "missing guard cases")
  IO.println s!"{pairs} profile pairs, {rivals} distinct rivals to legal candidates"
  IO.println s!"PASS {files} files and replies, {joins} joins, {subsets} choices, {valid} ordinary matchings, {negative} negative, {absent} infeasible files, {ties} files with tied optima"
LEAN
check_lean "$out/Guards.log" -DwarningAsError=true --run "$out/Guards.lean"
cat > "$out/OffersTest.lean" <<'LEAN'
import URMPostorderGraphDecision
open URMBitRun URMBitRun.Trial URMBitRun.Graph URMBitRun.Graph.Script

def choose : Uniform.Family := fun _ c l r i =>
  if i == 2 then none else
  let a := match c with
    | .leaf => 0
    | .join => 1
    | .one (.add j) => j.val
    | .one (.drop j) => j.val + 1
    | .one (.edge j k req allow v) => j.val+k.val+req.toNat+allow.toNat+v.natAbs
  some (BitVec.ofNat _ (i%3),[decide (a%2 = 0),l.isEmpty, r.isEmpty != (i == 0)])

def compete (x y : Word) : Word := x.zipWith (fun a b => a && !b) y

def sample (w t : Nat) (c : Cmd t) (ts : List Table) (acc : Table) (i : Nat) :
    IO (Nat × Bool × Bool × Bool) := do
  let b := t+1
  let j := Width.key b
  let h := Width.proposal b
  let u := word (BitVec.ofNat (Width.total b) i)
  let e : Env t := (c::[.leaf,.join],ts)
  let script := Trial.Cursor.file w e.1
  let bound := Uniform.time b 3 script.length
  let cap := u.length+Uniform.space t 3 12 script.length
  let rule := Uniform.compile choose
  let expected := (Ledger.work compete (choose t)).add j h e i acc
  let mut x : Uniform.Port := (u,Commit.result w e acc)
  let mut n := 0
  while n < 50000 do
    unless Uniform.cost x ≤ cap do throw (IO.userError "worker space")
    let some y := Uniform.step compete rule x | break
    x := y
    n := n+1
  let some (.post zero bank) := x.2.data | throw (IO.userError "missing post state")
  unless x.1 == u && x.2.script == script && x.2.slots == b && zero == (i == 0) &&
      bank == Commit.bank e expected && n ≤ bound && (Uniform.step compete rule x).isNone do
    throw (IO.userError s!"wrong desk, slots {b}, weight {w}, index {i}, {repr c}")
  let hit := (Uniform.candidate (choose t) e u).isSome
  return (n,zero,hit,expected.length > acc.length)

def main : IO Unit := do
  let mut offers := 0
  let mut ticks := 0
  let mut closes := 0
  let mut hits := 0
  let mut fresh := 0
  for t in [0,1,3] do
    let j := Width.key (t+1)
    let h := Width.proposal (t+1)
    let a : Fin (t+1) := ⟨t,Nat.lt_succ_self _⟩
    let rows := [Keyed.pack (j := j) (0,[true,false,true]),Keyed.pack (j := j) (1,[false,true,true])]
    let tests := [0,1,2,5,2^h-1,2^h,2^(h+j),2^(h+j)+2^h+1,2^(h+j+1),2^(2*j+h)-1]
    for w in [0,3,67] do
      let cs : List (Cmd t × List Table) :=
        [(.leaf,[]),(.one (.add a),[rows]),(.one (.drop 0),[[]]),(.join,[rows,rows]),
         (.join,[rows,[],rows]),(.one (.edge 0 a true false (-(2^w))),[rows,rows]),
         (.one (.edge a 0 false true (2^w-1)),[rows])]
      for (c,ts) in cs do
        for acc in [[],rows] do
          for i in tests do
            let (n,z,hit,newRow) ← sample w t c ts acc i
            offers := offers+1
            ticks := ticks+n
            closes := closes+z.toNat
            hits := hits+hit.toNat
            fresh := fresh+newRow.toNat
  IO.println s!"{offers} physical offers in {ticks} steps, {closes} close flags, {hits-fresh} competitions, {fresh} new rows, {offers-hits} misses"
LEAN
check_lean "$out/OffersTest.log" -DwarningAsError=true --run "$out/OffersTest.lean"
cat > "$out/Optimum.lean" <<'LEAN'
import URMPostorderGraphReference
open URMBitRun URMBitRun.Graph

-- Opposite edges occur in consecutive pairs. A two-edge matching
-- on four vertices covers all four. It is uniquely restricted exactly
-- when neither of the other two pairs is present in the graph.
def ends : List (Nat × Nat) := [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]

def weight (i : Nat) : Int :=
  ([-(2^90),-7,0,0,2^90,2^90+1] : List Int)[i]?.getD 0

def check (graph req allow : Nat) : IO (Option Int × Bool) := do
  let edges := (List.range 6).filter fun i => graph.testBit i
  let file : List (Row 2 96) := edges.map fun i =>
    let (x,y) := ends[i]?.getD (0,0)
    ((BitVec.ofNat 2 x, BitVec.ofNat 2 y),req.testBit i,allow.testBit i,BitVec.ofInt 97 (weight i))
  let pairs := [[0,1],[2,3],[4,5]].filter fun xs => xs.all edges.contains
  let short := [] :: edges.map (fun i => [i])
  let legal := fun xs : List Nat => xs.all (fun i => allow.testBit i) &&
    edges.all (fun i => !req.testBit i || xs.contains i)
  let candidates := short ++ (if pairs.length == 1 then pairs else [])
  let scores := (candidates.filter legal).map fun xs => (xs.map weight).sum
  let want := scores.max?
  let got := Reference.solve file
  unless got == want do
    throw (IO.userError s!"graph {graph} required {req} allowed {allow}, {got} vs {want}")
  return (got, want.isNone && (short ++ pairs).any legal)

def main : IO Unit := do
  let mut files := 0
  let mut absent := 0
  let mut negative := 0
  let mut blocked := 0
  for graph in [:64] do
    for (req,allow) in [(0,63),(1,63),(3,3),(5,63),(16,15),(graph,graph)] do
      let (res,diff) ← check graph req allow
      files := files+1
      absent := absent+res.isNone.toNat
      negative := negative+(decide (res.getD 0 < 0)).toNat
      blocked := blocked+diff.toNat
  unless blocked > 0 && negative > 0 do throw (IO.userError "missing signed cases")
  IO.println s!"{files} signed optima, {absent} infeasible, {negative} negative, {blocked} feasible only as ordinary matchings"
LEAN
check_lean "$out/Optimum.log" -DwarningAsError=true --run "$out/Optimum.lean"
cat > "$out/PendingTest.lean" <<'LEAN'
import URMPostorderGraphPendingCost
import URMPostorderGraphPendingFuel
open URMBitRun URMBitRun.Graph

def check {p w : Nat} (es : List (Row p w)) (tail : Trial.Word) : IO (Nat × Nat × Nat) := do
  let r := Release.start es tail
  let o := Trim.output es
  let mut z : Pending.State := .input r o
  let mut ticks := 0
  let mut fuel := 0
  let mut peak := 0
  let B := Gathered.length es.length+1
  for _ in [:4*es.length+6] do
    unless Pending.pending z ≤ B do throw (IO.userError "pending file potential")
    peak := max peak (RouteFields.charge Pending.traversal z)
    let some u := Pending.step z | break
    let charge := Pending.Fuel.bill z
    unless charge+Pending.Fuel.saved u ≤ Pending.Fuel.per r B+Pending.Fuel.saved z do
      throw (IO.userError "deferred edits")
    fuel := fuel+charge
    z := u
    ticks := ticks+1
  let .done saved file desc := z | throw (IO.userError "incomplete descriptor")
  unless saved == r && file == o && desc == RouteFields.goal es &&
      ticks == Pending.duration es && ticks ≤ 4*es.length+5 &&
      fuel ≤ Pending.Fuel.allowance es.length p && peak == Pending.reserve es tail do
    throw (IO.userError "duration, peak, routing or descriptor mismatch")
  let mut st := Handoff.Stage.masks r (Owners.output es)
  let mut steps := 0
  let bound := Pipeline.time es (Pending.time es)
  let space := Pipeline.space es tail (Pending.space es tail)
  for _ in [:bound+1] do
    unless Handoff.charge Pending.writer st ≤ space do throw (IO.userError "writer storage")
    let some u := Pending.writer.move st | break
    st := u
    steps := steps+1
  let .done saved result := st | throw (IO.userError "incomplete writer")
  unless steps ≤ bound && saved == r && result == Serial.preorder (tree es) &&
      (Pending.writer.move st).isNone do throw (IO.userError "writer result")
  return (ticks,fuel,steps)

def main : IO Unit := do
  let mut num := 0
  let mut pops := 0
  let mut fuel := 0
  let mut moves := 0
  for p in [0,1,2,4] do
    for w in [0,7,67] do
      for m in [:7] do
        for k in [:4] do
          let es : List (Row p w) := (List.range m).map fun i =>
            let x := if k == 0 then i else if k == 1 then 2*i else 0
            let y := if k == 3 then 0 else i*(k+1)+1
            ((BitVec.ofNat p x,BitVec.ofNat p y),i.testBit 0,i.testBit 1,
              BitVec.ofInt (w+1) ((i : Int)-3))
          let (n,b,q) ← check es [m.testBit 0,true,k.testBit 1]
          num := num+1
          pops := pops+n
          fuel := fuel+b
          moves := moves+q
  IO.println s!"PASS {num} descriptors in {pops} transitions, {fuel} subroutine fuel, {moves} writer transitions"
LEAN
check_lean "$out/PendingTest.log" -DwarningAsError=true --run "$out/PendingTest.lean"
cat > "$out/ProfilesTest.lean" <<'LEAN'
import URMPostorderGraphSignedPacket
open URMBitRun URMBitRun.Graph

def pairs : List (Nat × Nat) := [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]

def file (g req allow : Nat) (flip : Bool) : List (Row 2 96) :=
  let weights : List Int := [-(2^96),-11,0,0,2^96-1,2^96-1]
  let edges := (List.range 6).filter (fun i => g.testBit i)
  (if flip then edges.reverse else edges).map fun i =>
    let (u,v) := pairs[i]?.getD (0,0)
    let (x,y) := if flip then (v,u) else (u,v)
    ((BitVec.ofNat 2 x,BitVec.ofNat 2 y),req.testBit i,allow.testBit i,
      BitVec.ofInt 97 (weights[i]?.getD 0))

-- With all four vertices covered, exactly one of the three partitions
-- into opposite edges must be present. Count forbidden rivals too.
def oracle (g req allow : Nat) : Option Int :=
  let wt : List Int := [-(2^96),-11,0,0,2^96-1,2^96-1]
  let present := fun i => g.testBit i
  let edges := (List.range 6).filter present
  let full := [[0,1],[2,3],[4,5]].filter fun xs => xs.all present
  let choices := [] :: (edges.map (fun i => [i]) ++ if full.length == 1 then full else [])
  let ok := fun xs : List Nat => xs.all (fun i => allow.testBit i) &&
    edges.all (fun i => !req.testBit i || xs.contains i)
  ((choices.filter ok).map fun xs => (xs.map (fun i => wt[i]?.getD 0)).sum).max?

def check (g req allow : Nat) (flip : Bool) : IO (Option Int × Work.Counts) := do
  let es := file g req allow flip
  let d := tree es
  let t := width es
  let s := Bitmap.width es.length 96
  let x := Work.run (Profiles.alg t) d
  let z := Typed.probe (Profiles.initial t) x.rows
  let want := oracle g req allow
  let tail := [true,false,false,true]
  let result := Bitmap.evaluate false (packet es ++ tail)
  unless z == want && result == some (tail,want) do
    throw (IO.userError s!"wrong output {g} {req} {allow} {flip} {z} {result} {want}")
  let rows := Typed.solve (Bitmap.packed t s) d
  unless rows == x.rows.map (Bitmap.store s) &&
      x.cost.hits+x.cost.saved == x.cost.offers && x.cost.offers ≤ 2*x.cost.requests &&
      x.cost.products ≤ 2*x.cost.offers do throw (IO.userError "row order or work counts")
  for y in x.rows do
    unless Compact.decode (Compact.encode y.1) == y.1 &&
        Bitmap.decode (Bitmap.encode y.1) == y.1 &&
        (BitVec.ofInt s y.2).toInt == y.2 do throw (IO.userError "lost row")
  let v := PacketReply.field es
  let branch := SignedPacket.family s v t
  let answer := Readout.answer (Bitmap.compete s v) branch 1 0 v d
  unless answer.length == v+1 && Bitmap.unpack s answer == want do
    throw (IO.userError "controller format")
  return (z,x.cost)

def main : IO Unit := do
  let mut total := Work.zero
  let mut files := 0
  let mut absent := 0
  let mut neg := 0
  let mut large := 0
  for g in [:64] do
    for (req,allow) in [(0,63),(1,63),(3,3),(5,63),(16,15),(g,g),(0,0),(48,63)] do
      for flip in [false,true] do
        let (z,c) ← check g req allow flip
        files := files+1
        absent := absent+z.isNone.toNat
        neg := neg+(decide (z.getD 0 < 0)).toNat
        large := large+(decide ((z.getD 0).natAbs > 2^96)).toNat
        total := Work.add total c
  unless large > 0 && neg > 0 && total.hits > 0 do throw (IO.userError "missing cases")
  IO.println s!"PASS {files} signed files, {absent} absent, {neg} negative, {large} beyond one input word"
  IO.println s!"requests {total.requests}, offers {total.offers}, products {total.products}, tests {total.tests}, hits {total.hits}, saved {total.saved}"
LEAN
check_lean "$out/ProfilesTest.log" -DwarningAsError=true --run "$out/ProfilesTest.lean"
cat > "$out/DuelTest.lean" <<'LEAN'
import URMPostorderGraphDuel
open URMBitRun URMBitRun.Graph

def check (n r i j : Nat) : IO (Nat × Bool) := do
  let x := BitVec.ofNat (n+1) i
  let y := BitVec.ofNat (n+1) j
  let a := Bitmap.pad r x
  let b := Bitmap.pad r y
  let mut z := Duel.start n a b
  let mut ticks := 0
  for _ in [:Duel.time r+1] do
    unless Duel.cells z ≤ Duel.space n r do throw (IO.userError "competition peak")
    let some v := Duel.step z | break
    z := v
    ticks := ticks+1
  let .done out := z | throw (IO.userError "unfinished competition")
  let want := if x.toInt < y.toInt then b else a
  unless out == want && ticks == 2*r+2 && out == Bitmap.compete (n+1) r a b do
    throw (IO.userError "wrong winner or time")
  return (ticks,x.toInt < y.toInt)

def main : IO Unit := do
  let mut trials := 0
  let mut right := 0
  let mut ticks := 0
  for n in [0,1,2,3,4,5,96] do
    let xs := if n == 96 then [0,1,2^96-1,2^96,2^96+1,2^97-1] else List.range (2^(n+1))
    for i in xs do
      for j in xs do
        for r in [n+1,n+6] do
          let (t,lt) ← check n r i j
          trials := trials+1
          right := right+lt.toNat
          ticks := ticks+t
  IO.println s!"PASS {trials} competitions, {right} right winners, {ticks} transitions"
LEAN
check_lean "$out/DuelTest.log" -DwarningAsError=true --run "$out/DuelTest.lean"
cat > "$out/GridTest.lean" <<'LEAN'
import URMPostorderGraphSignedPlan
open URMBitRun URMBitRun.Graph

def main : IO Unit := do
  for w in [0,3,96] do
    let file : List (Row 0 w) := []
    let suffix := [true,false,true]
    let got := Bitmap.evaluate true (packet file ++ suffix)
    unless got == some (suffix,some 0) do throw (IO.userError "padded empty graph")
  IO.println "PASS 3 complete empty-graph grids of 128 events with suffixes"
LEAN
check_lean "$out/GridTest.log" -DwarningAsError=true --run "$out/GridTest.lean"
cat > "$out/ForestTest.lean" <<'LEAN'
import URMPostorderGraphForestPins
open URMBitRun URMBitRun.Graph URMBitRun.Graph.ForestKey
open URMBitRun.Graph.ForestTrial URMBitRun.Graph.ForestPins

def sample (b n m seed : Nat) (hb : 0 < b) (hn : n ≤ 3*b) (hm : m ≤ 3*b) : Key b :=
  let left := fun i => (Sum.inl ⟨i%b,Nat.mod_lt _ hb⟩ : Vertex b n)
  let right := fun i => if h : 0 < n then Sum.inr ⟨i%n,Nat.mod_lt _ h⟩ else left i
  let digit := fun i => (⟨(i+seed)%(b+m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (b+m+1))
  ⟨⟨n,by omega⟩,⟨m,by omega⟩,fun i => i.val%2 == seed,fun i => i.val%3 == seed,
    fun i => if seed == 0 then (left i.val,right i.val) else (right i.val,left i.val),
    fun i => i.val%3 == seed,fun (x : Token b m) => match x with
      | .inl i => digit i.val
      | .inr i => digit (b+i.val)⟩

def toy : Rules 0 8 where
  start := ⟨[(empty 1,BitVec.ofInt 8 (-7)),(empty 1,BitVec.ofInt 8 (-2))],by decide⟩
  unary _ x := ⟨[(x,1)],by change 1 ≤ count 1; decide⟩
  join x _ := ⟨[(x,0)],by change 1 ≤ count 1; decide⟩

def main : IO Unit := do
  let mut seen := 0
  for b in [0,1,2,4,8,9,10,16,33] do
    unless put (empty b) == 0 do throw (IO.userError "root")
    if hb : 0 < b then
      for n in [0,1,3*b] do
        for m in [0,1,3*b] do
          if h : n ≤ 3*b ∧ m ≤ 3*b then
            for seed in [:3] do
              let k := sample b n m seed hb h.1 h.2
              let some y := get b (put k) | throw (IO.userError "decoder")
              unless y.1.val == n && y.2.1.val == m && put k == put y do
                throw (IO.userError "fields")
              seen := seen+1
  let mut total := 0
  for n in [:6] do
    let xs := orders n
    unless xs.length == (n+1)^n do throw (IO.userError "count")
    for f in xs, i in [:xs.length] do
      unless rank n n f == i do throw (IO.userError "ordinal")
      for j in List.finRange n do
        unless (f j).val == i/(n+1)^j.val%(n+1) do throw (IO.userError "digit")
      total := total+1
  let row := fun z => Typed.row (codec 1 8) (empty 1,BitVec.ofInt 8 z)
  let pair := branch toy .join (row (-2)) (row (-7))
  unless pair 0 == some (0,Bitmap.pad 8 (BitVec.ofInt 8 (-9))) && (pair 1).isNone do
    throw (IO.userError "join")
  let d : Script.Code 0 0 0 := .join .leaf .leaf
  unless output toy d == Readout.reply 8 (some (Bitmap.pad 8 (BitVec.ofInt 8 (-4)))) do
    throw (IO.userError "maximum")
  IO.println s!"PASS {seen} forest rows, 9 roots, {total} pin functions, signed join and maximum"
LEAN
check_lean "$out/ForestTest.log" -DwarningAsError=true --run "$out/ForestTest.lean"

cat > "$out/FineTest.lean" <<'LEAN'
import URMPostorderGraphFinePacket
import URMPostorderGraphRipplePacket
open URMBitRun URMBitRun.Graph URMBitRun.Graph.Script

def compete (r i j : Nat) : IO (Nat × Nat) := do
  let x := BitVec.ofNat r i
  let y := BitVec.ofNat r j
  let mut add := Ripple.State.add false (word x) (word y) []
  let mut count := 0
  for _ in [:2*r+3] do
    unless Ripple.cells add ≤ 3+2*r do throw (IO.userError "adder space")
    let some z := Ripple.step add | break
    add := z
    count := count+1
  unless add == .done (word (BitVec.ofInt r (x.toInt+y.toInt))) && count == 2*r+2 do
    throw (IO.userError "adder")
  let mut split := HalfSum.start (word x ++ word y)
  let mut steps := 0
  for _ in [:HalfSum.time r+1] do
    unless HalfSum.cells split ≤ HalfSum.space r do throw (IO.userError "split space")
    let some z := HalfSum.step split | break
    split := z
    steps := steps+1
  unless split == HalfSum.finish (word (x+y)) && steps == 6*r+5 do
    throw (IO.userError "split and add")
  let mut comp := Measure.start (word x) (word y)
  let mut ticks := 0
  for _ in [:4*r+5] do
    unless Measure.cells comp ≤ 4+3*r do throw (IO.userError "measuring space")
    let some z := Measure.step comp | break
    comp := z
    ticks := ticks+1
  let winner := word (BitVec.ofInt r (max x.toInt y.toInt))
  unless comp == Measure.finish winner && ticks == 4*r+4 do throw (IO.userError "winner")
  return (count,ticks)

def trial (r : Nat) (i j : Int) (key : Nat) : IO Nat := do
  let score := fun v => word (BitVec.ofInt r v)
  let row := fun k v => (BitVec.ofNat 2 k,score v)
  let rows := [row 0 j,row 1 j,row 2 j]
  let offer := row key i
  let old := Trial.Lookup.encode (rows.map Keyed.pack)
  let mut s := FineInsert.State.scan (Splice.start old (word offer.1) offer.2)
  let mut n := 0
  let mut d := 0
  for _ in [:FineInsert.time 2 r+1] do
    unless FineInsert.cells s ≤ FineInsert.space 2 r do throw (IO.userError "insertion space")
    if let .duel .. := s then d := d+1
    let some z := FineInsert.step s | break
    s := z
    n := n+1
  let expected := if key == 3 then rows++[offer]
    else rows.set key (row key (max (BitVec.ofInt r i).toInt (BitVec.ofInt r j).toInt))
  let target := Trial.Lookup.encode (expected.map Keyed.pack)
  let want := key*(13+3*r) + (if key == 3 then r+6 else 18+3*r+(4*r+5))
  unless s == .scan (Splice.finish target) && n == want && d == (if key == 3 then 0 else 4*r+5) do
    throw (IO.userError s!"insertion {r} {i} {j} {key} ticks {n} want {want}, duel {d}")
  return n

def main : IO Unit := do
  let mut additions := 0
  let mut splits := 0
  let mut duels := 0
  let mut comparisons := 0
  let mut insertions := 0
  let mut ticks := 0
  for r in [1,2,3,4,5,6,97] do
    let xs := if r == 97 then [0,1,2^96-1,2^96,2^96+1,2^97-1] else List.range (2^r)
    for i in xs do
      for j in xs do
        let (a,b) ← compete r i j
        additions := additions+a
        splits := splits+(6*r+5)
        duels := duels+b
        comparisons := comparisons+1
    for i in [0,1,-1,2^96-1,-(2^96 : Int)] do
      for j in [0,1,-1,2^96-1,-(2^96 : Int)] do
        for k in [:4] do
          ticks := ticks+(← trial r i j k)
          insertions := insertions+1
  IO.println s!"PASS {comparisons} pairs, {additions} adder steps, {splits} split and add steps, {duels} measured comparison steps"
  IO.println s!"PASS {insertions} signed insertions, {ticks} steps"
LEAN
check_lean "$out/FineTest.log" -DwarningAsError=true --run "$out/FineTest.lean"
cat > "$out/BatchTest.lean" <<'LEAN'
import URMPostorderGraphBatchCosts
open URMBitRun URMBitRun.Graph

def route (p : Nat) (j out : List Nat) (drop : Bool) : IO Nat := do
  let r : URMSeparator.Slots.Map 3 := fun x => ⟨x%4,by omega⟩
  let f : Write.Fields := {tags := [.arc], scores := [true,false]}
  let xs := BatchProbe.labels p j
  let ys := BatchProbe.labels p out
  let u := (Allot.words r j).reverse
  let mut a := BatchProbe.Route.check drop u f (BatchProbe.start xs ys)
  let cap := 2+BatchProbe.space j.length out.length p+(f.size+j.length*14+4)
  let cost := BatchProbe.time j.length out.length p+Edits.time r j+1
  let mut ticks := 0
  for _ in [:cost+1] do
    unless BatchProbe.bits a ≤ cap do throw (IO.userError "edit space")
    let some z := BatchProbe.move a | break
    a := z
    ticks := ticks+1
  let keep := fun x => decide (x ∉ out)
  unless ticks == cost && a == .emit (Dict.idle ys) (Edits.finish drop r j keep f) do
    throw (IO.userError "edit mismatch")
  return ticks

def flags (t : Nat) (xs : List (Profiles.Entry t)) : IO Nat := do
  let queries := BatchProbe.dictionary (BatchProbe.tests t)
  let table := BatchProbe.dictionary xs
  let mut a := BatchProbe.start queries table
  let cost := BatchProbe.fee xs
  let mut ticks := 0
  for _ in [:cost+1] do
    unless BatchProbe.cells a ≤ BatchProbe.space (2^(t+1)) xs.length (t+3) do
      throw (IO.userError "normalization space")
    let some z := BatchProbe.step false a | break
    a := z
    ticks := ticks+1
  let want := Compact.flags (Profiles.normal xs)
  unless ticks == cost && a == .done (Dict.idle table) want do throw (IO.userError "flags")
  return ticks

def main : IO Unit := do
  let mut steps := 0
  let mut cases := 0
  for p in [:5] do
    let top := 2^p-1
    let files := [[],[0],[top],[0,top],[top,0,top],[0,0,0,top]]
    for j in files do
      for out in files do
        for b in [false,true] do
          steps := steps+(← route p j out b)
          cases := cases+1
  IO.println s!"PASS {cases} edit batches, {steps} steps"
  let mut total := 0
  let mut jobs := 0
  for t in [:4] do
    let a := Profiles.catalog t
    let overflow : Profiles.Entry t := (fun _ => 2,false)
    for xs in [[],[overflow],a,a.reverse,a++a,overflow::a,Profiles.product a a] do
      total := total+(← flags t xs)
      jobs := jobs+1
  IO.println s!"PASS {jobs} normalization batches, {total} steps"
LEAN
check_lean "$out/BatchTest.log" -DwarningAsError=true --run "$out/BatchTest.lean"
