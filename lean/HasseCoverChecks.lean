import HasseDecode
import HasseMatrixAccess
import HasseReadoutTime
import HasseSignedDivide
import HasseRecords
import HasseLoops
import HasseCensusFlow
import HasseOrderSetup
import HasseOrderLoop
import HasseOrderTerm
import HasseTableFlow
import HasseGridFilter
import HasseGridSize
import HasseController
import HasseConsumer
import HassePoints
import HassePairs
import HasseLagrange
import HassePointReader
import HasseRecordSolver
import HasseRowDotTime
import HasseIndexedSolver
import HasseSparseEntry
import HasseControllerReplay
import HasseInputClock
import HasseReplayBarrier
import HasseCallClock
import HasseResumeHalt
import HasseReconstructionTime
import HasseSweepTime
import HasseRootSetup
import HasseGridVisits
import HasseGridDrains
import HasseRecursiveTrial
import HasseArithmeticClock
import HasseEdgeAdvance
import HasseEdgeClock
import HasseEdgePredictions
import HasseAntichainDrain
import HasseEntryResult
import HasseEntrySquare
import HasseHeaderWalk
import HassePairedSlice
import HassePortObservation
import HassePairedStream
import HasseWitnessChunks
import HasseWitnessCompact
import HasseCopyWitness
import HassePairedBalance
import HasseActionRank
import HassePairedQueries
import HasseRecorderFile
import HasseRecorderIndex
import HasseScanWindow
import HasseScanBoundary
import HassePairedCoverage
import HassePairedGaps
import HasseSplitObservation
import HasseTandemWidth
import HasseTandemRun
import HasseWidthPackets
import HasseWidthAcceptance
import HasseWindowIndex
import HasseStrictWidth
import HasseStrictObservation
import HasseGuideObservation
import HasseConstantSpan
import HasseDivisionGap
import HasseScanInterior
import HasseInteriorPackets
import HasseCanonicalRuns
import HasseFinalLedger
import HasseProbeCuts
import HasseProbeInverse
import HasseProbeResume
import HasseSampleWindows
import HasseOrderedSelection
import HasseUnitPacketRun
import HasseMiddleProbes
import HasseGapFrequency
import HasseGapRuns
import HasseUnitCrop
import HassePacketSamples
import HasseEventStop
import HasseEventHalt
import HassePairedWordRuns
import HassePairedSupply
import HassePairedTileReplay
import HassePairedGuided
import HassePacketRecord
import HasseRecorderView
import HasseColumnTags
import HasseOrderedSurvey
import HasseColumnMasks
import HasseMultiplyActions
import HasseDivideActions
import HasseWidthCursor
import HasseEdgeMinors
import HasseEdgeMasks
import HasseEdgeVisitData
import HasseEdgeTailData
import HasseEdgeSlices
import HasseEdgePivotData
import HasseEdgeWeights
import HasseAntichainNumbers
import HasseAntichainPolynomial
import HasseGridPacking
import HasseSignClock

/-! Executable regression checks for the two standalone report trees.
Run after building the modules listed in VERIFY-187.md. -/
namespace HasseCoverChecks
open HasseCounting HasseCounting.Exec HasseCounting.Stack CoMoMRecursiveEvaluator
open HasseVertexCoverFPT CoMoMGenericMinors

def antichain (n : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++ List.replicate (n*n) false

/-- An antichain on `n` labels. -/
def antichainInput (n : ℕ) : Input where
  n := n
  ltTable _ _ := false
  irrefl _ := by simp
  trans := by simp

def two (b : Bool) := recover
    (fun (_ : Fin 2) (_ : Alphabet 2) => if b then 1 else 0)
    (integerMatrix (fun k => k.val) (exponent 2)) 2 (fun _ => 1)

def chain (n : ℕ) : Input where
  n := n
  ltTable i j := decide (i < j)
  irrefl i := by simp
  trans := by simp only [decide_eq_true_eq]; exact fun h k => lt_trans h k

/-- Two disjoint chains on `a` and `b` labels. -/
def twoChains (a b : ℕ) : Input where
  n := a + b
  ltTable i j := decide (i < j ∧ (i.val < a ↔ j.val < a))
  irrefl i := by simp
  trans := by
    intro i j k hij hjk
    simp only [decide_eq_true_eq] at *
    exact ⟨lt_trans hij.1 hjk.1,hij.2.trans hjk.2⟩

/-- Divisibility on the numbers `1, …, n`. -/
def divisors (n : ℕ) : Input where
  n := n
  ltTable i j := decide (i ≠ j ∧ (i.val + 1) ∣ (j.val + 1))
  irrefl i := by simp
  trans := by
    intro i j k hij hjk
    simp only [decide_eq_true_eq] at *
    refine ⟨fun e => ?_,Nat.dvd_trans hij.2 hjk.2⟩
    subst e
    exact hij.1 (Fin.ext (by have := Nat.dvd_antisymm hij.2 hjk.2; omega))

def word (w n : ℕ) := (List.range w).map fun i => n.testBit i

def arithmetic (i j : ℕ) : Bool :=
  let x := word 6 i
  let y := word 6 j
  let d := word 7 j
  let qr := Stack.Div.divide x.reverse d (List.replicate 7 false) []
  [true,false].all (fun b => value (addWord x y b) == i+j+bit b) &&
    value (Stack.product x.reverse (word 12 j) (List.replicate 12 false)) == i*j &&
    (j == 0 || (value qr.1 == i/j && value qr.2 == i%j))

def simulate {K L : Type} [DecidableEq K] (p : Program K L) :
    ℕ → Option L × Store K → Option L × Store K
  | 0, t => t
  | _+1, (none,s) => (none,s)
  | n+1, (some l,s) => simulate p n (execute (p l) s)

def testQuery (n : ℕ) (i j : Fin n) : Bool :=
  let s : Store Unit := fun _ => [false,true]
  let t := comparisonBits (chain n)
  let a := j.val+n*i.val
  let ticks := i.val*(2*n+3)+1+(2*a+2)+(a+1)
  let r := simulate Row.query ticks (some .row,Row.store s t i.val n j.val 0)
  r.1 == some (.done (decide (i < j))) &&
    decide (∀ k, r.2 k = Row.store s t 0 n 0 0 k)

def testDivision (x y : ℤ) (answer : ℕ) : Bool :=
  let s : Store Unit := fun _ => [false,true]
  let r := simulate Stack.Div.controller (Stack.Div.ticks 8 8)
    (some .start,Stack.Div.prepared s 6 x y)
  r.1 == some .done && value (r.2 (.other none)) == answer &&
    value (r.2 .acc) == 0 && r.2 .operand == Stack.Div.magnitude 6 y &&
    r.2 .factor == [] && r.2 .saved == [] && r.2 .result == [] &&
    r.2 (.other (some ())) == [false,true]

def aluRegs : List Routines.Alu :=
  [.acc,.operand,.factor,.saved,.result,.other none,.other (some ())]

def sameAlu (s t : Store Routines.Alu) : Bool := aluRegs.all fun k => s k == t k

def runsTo {S E : Type} [DecidableEq E] (r : Routine Routines.Alu S E) (a : S) (e : E)
    (n : ℕ) (s t : Store Routines.Alu) : Bool :=
  match simulate r.prog n (some (.inl a),s) with
  | (some (.inr x),u) => x == e && sameAlu u t
  | _ => false

/-- Every signed operation on five-bit words, run for its exact proved cost. -/
def testSigned (x y : ℤ) : Bool :=
  let w := 5
  let ex := enc w x
  let ey := enc w y
  let alu := Routines.alu
  runsTo (Routines.ripplePass id) (.run false) () (2*w+2) (alu ex ey [] [] [] [] [])
      (alu [] [] (enc w (x+y)) [] [] [] []) &&
    runsTo (Routines.ripplePass (!·)) (.run true) () (2*w+2) (alu ex ey [] [] [] [] [])
      (alu [] [] (enc w (x-y)) [] [] [] []) &&
    runsTo Routines.negPass (.run true) () (2*w+2) (alu ex ey [] [] [] [] [])
      (alu [] ey (enc w (-x)) [] [] [] []) &&
    runsTo Routines.signPass (.look false) (decide (x < 0)) (2*w+2) (alu ex ey [] [] [] [] [])
      (alu ex ey [] [] [] [] []) &&
    runsTo Routines.mulPass .load () (Routines.mulCost w) (alu ex ey [] [] [] [] [])
      (alu [] [] (enc w (x*y)) [] [] [] [])

/-- Exact signed division of `q*y` by `y` on five-bit words. -/
def testExact (q y : ℤ) : Bool :=
  let x := q*y
  !decide (-16 ≤ x ∧ x < 16) || runsTo Routines.divPass (.signA false) ()
    (Routines.divCost 4 (decide (x < 0)) (decide (y < 0)))
    (Routines.alu (enc 5 x) (enc 5 y) [] [] [] [] []) (Routines.alu [] [] (enc 5 q) [] [] [] [])

def recRegs : List Records.Rec := [.tab,.idx,.wid,.cnt,.buf,.tmp,.io]

/-- Read and overwrite every record of a four-record table of width three. -/
def testRecords : Bool :=
  let rs := [[true,false,false],[false,true,true],[true,true,false],[false,false,true]]
  let new := [true,false,true]
  let same (s t : Store Records.Rec) := recRegs.all fun k => s k == t k
  (List.range 4).all fun i =>
    (match simulate (Records.recordOp false).prog (Records.readCost i 3)
        (some (.inl .next),Records.recs rs.flatten (unary i) (unary 3) [] [] [] [false]) with
      | (some (.inr ()),u) => same u (Records.recs rs.flatten [] (unary 3) [] [] [] (rs[i]! ++ [false]))
      | _ => false) &&
    (match simulate (Records.recordOp true).prog (Records.writeCost i 3)
        (some (.inl .next),Records.recs rs.flatten (unary i) (unary 3) [] [] [] (new ++ [false])) with
      | (some (.inr ()),u) => same u (Records.recs (rs.set i new).flatten [] (unary 3) [] [] [] [false])
      | _ => false)

/-- Share the standalone program with the exact clock. -/
def flowProg {K : Type} (F : Flow K) : Program K (Option F.Lbl) := Replay.standalone F

/-- Run a flow to its exit within `ticks` labels. -/
def runFlow {K : Type} [DecidableEq K] (F : Flow K) (ticks : ℕ) (s : Store K) :
    Option (Store K) :=
  match simulate (flowProg F) ticks (some (F.entry some none),s) with
  | (none,t) => some t
  | _ => none

/-- `simulate` in bursts of `c` labels on the stacks `0, …, m-1`, which are copied
into an array between bursts. A store built by `execute` reads a stack through
every update since the last copy, so the copies keep long runs fast. -/
def simulateA {L : Type} (m c : ℕ) (p : Program ℕ L) :
    ℕ → Option L × Array (List Bool) → Option L × Array (List Bool)
  | 0, t => t
  | n+1, (l,a) =>
    match simulate p c (l,fun k => a.getD k []) with
    | (none,s) => (none,(Array.range m).map s)
    | (some l',s) => simulateA m c p n (some l',(Array.range m).map s)

/-- Run a flow on the stacks below `m` to its exit within `bursts` bursts of 32
labels. Use it only for flows that touch no stack from `m` on. -/
def runFlowA (F : Flow ℕ) (m bursts : ℕ) (s : Store ℕ) : Option (Store ℕ) :=
  match simulateA m 32 (flowProg F) bursts (some (F.entry some none),(Array.range m).map s) with
  | (none,a) => some fun k => a.getD k []
  | _ => none

/-- The transitions from `(l, s)` to the halt, the halt transition of the exit
label included, when their number is below the budget `c`. One extra budget
unit is spent observing the halted label. -/
def stepsWithin {K L : Type} [DecidableEq K] (p : Program K L) :
    ℕ → Option L × Store K → Option ℕ
  | 0, _ => none
  | _+1, (none, _) => some 0
  | c+1, (some l, s) => (stepsWithin p c (simulate p 1 (some l, s))).map (· + 1)

/-- `simulate` in bursts of `c` labels on the stacks `ks`, which are copied into an
array between bursts. The result carries the number of transitions up to the exit
label, the halt transition excluded, which is the number counted by `Runs`. -/
def simulateC {K L : Type} [DecidableEq K] (ks : List K) (c : ℕ) (p : Program K L) :
    ℕ → ℕ → Option L × Array (List Bool) → Option (Store K × ℕ)
  | 0, _, _ => none
  | _+1, t, (none, a) =>
      some (fun k => ((ks.idxOf? k).bind (fun i => a[i]?)).getD [], t)
  | n+1, t, (some l, a) =>
      let s : Store K := fun k => ((ks.idxOf? k).bind (fun i => a[i]?)).getD []
      match simulate p c (some l, s) with
      | (none, s') =>
          match stepsWithin p (c+1) (some l, s) with
          | some m =>
              some (fun k => ((ks.idxOf? k).bind (fun i => (ks.map s')[i]?)).getD [], t + (m - 1))
          | none => none
      | (some l', s') => simulateC ks c p n (t + c) (some l', (ks.map s').toArray)

/-- Stores on numbered stacks with the given contents and every other stack empty. -/
def storeOf (l : List (ℕ × List Bool)) : Store ℕ := fun k => ((l.find? (·.1 == k)).map (·.2)).getD []

/-- Count the offset vectors of degree at most `M` in `r` coordinates by an offset sweep. -/
def testOffsets (r M : ℕ) : Bool :=
  let F := Odometer.offsetSweep 0 1 2 3 4 5 6 7 8 (put 9 true)
  let s := storeOf [(0,ulist (List.replicate r M)),(2,unary M)]
  match runFlow F 1000000 s with
  | some t => t 9 == unary ((M+r).choose r) && t 0 == s 0 && t 2 == s 2 &&
      (List.range 9).all (fun k => k == 0 || k == 2 || t k == [])
  | none => false

/-- Count the index tuples of `h` entries below `h` without violations by an order sweep. -/
def testOrders (h : ℕ) (Q : Flow ℕ) (answer : ℕ) : Bool :=
  let F := Odometer.orderSweep 0 1 2 3 4 5 6 7 8 9 10 11 12 Q (put 13 true)
  let s := storeOf [(0,ulist (List.replicate h (h-1))),(2,unary (h-1))]
  match runFlow F 10000000 s with
  | some t => t 13 == unary answer && t 0 == s 0 && t 2 == s 2 &&
      (List.range 13).all (fun k => k == 0 || k == 2 || t k == [])
  | none => false

/-- Run the order sweep with the table oracle on the core of `I`, count its passes
and compare with the evaluator's core orders. -/
def testCoreSweep (I : Input) (answer : ℕ) : Bool :=
  let cs := Exec.core I
  let h := cs.length
  let F := Odometer.orderSweep 0 1 2 3 4 5 6 7 8 9 10 11 12
    (Odometer.coreOracle 13 7 8 14 15 16 17 18 19 20 21 11) (put 22 true)
  let s := storeOf [(0,ulist (List.replicate h (h-1))),(2,unary (h-1)),
    (13,ulist (Odometer.ids cs)),(18,unary I.n),(21,comparisonBits I)]
  match runFlow F 100000000 s with
  | some t => t 22 == unary answer && answer == (Exec.candidates I).card &&
      (List.range 22).all (fun k => t k == s k)
  | none => false

/-- Run the census flow on the core of `I` with the order word `w`, and compare
the census stack with the census of the order that the word names. -/
def testCensus (I : Input) (w : List ℕ) : Bool :=
  let cs := Exec.core I
  let r := Census.Reg.ctorIdx
  let s := storeOf [(r .core,ulist (Odometer.ids cs)),(r .width,unary I.n),
    (r .table,comparisonBits I),(r .word,ulist w),(r .size,unary cs.length)]
  match runFlow (Census.censusFlow r) 100000000 s with
  | some t => t (r .census) ==
        ulist (Census.census (Odometer.pick cs w) (types cs.length) (Census.vertices I)) &&
      (List.range 29).all (fun k => k == r .census || t k == s k)
  | none => false

/-- Run the greedy cover and then the setup of the order sweep on `I`. The core
stack must hold the label numbers of the evaluator's core, and stacks 19, 20 and
21 the first tuple and the digit bound of the sweep and the length of the core. -/
def testCover (I : Input) : Bool :=
  let r := Cover.Reg.ctorIdx
  let h := (Exec.core I).length
  let s := storeOf [(r .width,unary I.n),(r .table,comparisonBits I)]
  let F := Flow.seq (Cover.coverFlow r)
    (Odometer.setupFlow (r .core) (r .counts') 19 20 21 22 (r .temp))
  match runFlow F 100000000 s with
  | some t => t (r .core) == ulist (Odometer.ids (Exec.core I)) &&
      t 19 == ulist (Odometer.unrank h h (h^h-1)) && t 20 == unary (h-1) && t 21 == unary h &&
      (List.range 23).all (fun k => k == r .core || k == 19 || k == 20 || k == 21 || t k == s k)
  | none => false

/-- Stack numbers for the order stage: its own stacks below 30, the private stacks
of the greedy cover from 30, and those of the census flow from 60. -/
def loopIdx : Loop.Reg → ℕ
  | .cover x => 30 + x.ctorIdx
  | .cen x => 60 + x.ctorIdx
  | x => x.ctorIdx

/-- Run the order stage on `I` with a consumer that counts the core orders on
stack 90 and copies each census onto stack 91. The count must be the number of
the evaluator's core orders, stack 91 the fold of the censuses over the rounds,
and every other stack must be restored. -/
def testOrderStage (I : Input) : Bool :=
  let r := loopIdx
  let s := storeOf [(r .width,unary I.n),(r .table,comparisonBits I)]
  let k := Flow.seq (put 90 true) (copyAll (r .census) 91 92)
  let cen := Loop.acc I (fun j b => (ulist (Loop.roundCensus I j)).reverse ++ b) []
    (Loop.rounds I)
  match runFlowA (Loop.ordersFlow r k) 93 1000000 s with
  | some t => t 90 == unary (Exec.candidates I).card && t 91 == cen &&
      (List.range 93).all (fun k => k == 90 || k == 91 || t k == s k)
  | none => false

/-- The signed word flows at width `w` on `a` and `b`. The arithmetic unit lies on
stacks 0 to 6: left and right operand, output, factor, saved, result and quotient.
The sign test writes its branch on stack 7. -/
def testWordFlows (w : ℕ) (a b : ℤ) : Bool :=
  let u : Arith.Wiring ℕ := ⟨0,1,2,3,4,5,6⟩
  let s := storeOf [(0,enc w a),(1,enc w b)]
  let out (F : Flow ℕ) (r v : List Bool) : Bool := match runFlowA F 8 1000 s with
    | some t => t 0 == [] && t 1 == r && t 2 == v &&
        (List.range 8).all (fun k => k ≤ 2 || t k == [])
    | none => false
  let sign := match runFlowA (Arith.signFlow u (put 7 true) (put 7 false)) 8 1000 s with
    | some t => t 7 == [decide (a < 0)] && (List.range 7).all (fun k => t k == s k)
    | none => false
  out (Arith.addFlow u) [] (enc w (a+b)) && out (Arith.subFlow u) [] (enc w (a-b)) &&
    out (Arith.negFlow u) (enc w b) (enc w (-a)) && out (Arith.mulFlow u) [] (enc w (a*b)) && sign

/-- Lay down the word of the unary `n` at width 8. The arithmetic unit lies on
stacks 0 to 6, the width on stack 7, `n` on stack 9 and the word on stack 12. -/
def testNatWord (n : ℕ) : Bool :=
  let u : Arith.Wiring ℕ := ⟨0,1,2,3,4,5,6⟩
  let s := storeOf [(7,unary 8),(9,unary n)]
  match runFlowA (Arith.natWordFlow u 7 8 9 10 11 12 13 14) 15 1000 s with
  | some t => t 12 == enc 8 n && (List.range 15).all (fun k => k == 12 || t k == s k)
  | none => false

/-- Multiply `p` by the product of the factorials of `l` at width 24. The
arithmetic unit lies on stacks 0 to 6, the list on stack 7, the width on stack 9
and the product on stack 15. -/
def testFactorials (l : List ℕ) (p : ℤ) : Bool :=
  let u : Arith.Wiring ℕ := ⟨0,1,2,3,4,5,6⟩
  let s := storeOf [(7,ulist l),(9,unary 24),(15,enc 24 p)]
  match runFlowA (Arith.factorialsFlow u 7 8 9 10 11 12 13 14 15 16 17) 18 100000 s with
  | some t => t 15 == enc 24 (p * Arith.factProd l) &&
      (List.range 18).all (fun k => k == 15 || t k == s k)
  | none => false

/-- Exact division of `q*y` by `y` at width 10, with the arithmetic unit on
stacks 0 to 6. -/
def testDivFlow (q y : ℤ) : Bool :=
  let u : Arith.Wiring ℕ := ⟨0,1,2,3,4,5,6⟩
  let s := storeOf [(0,enc 10 (q*y)),(1,enc 10 y)]
  match runFlowA (Arith.divFlow u) 7 1000 s with
  | some t => t 2 == enc 10 q && (List.range 7).all (fun k => k == 2 || t k == [])
  | none => false

/-- Read record `i` of a table of four records of width three onto the left
operand of the arithmetic unit, negate it, and write the result as record `j`.
The table lies on stack 7, with its index, width and scratch stacks on 8 to 12. -/
def testTableFlow (i j : ℕ) : Bool :=
  let u : Arith.Wiring ℕ := ⟨0,1,2,3,4,5,6⟩
  let vs : List ℤ := [1,-2,3,0]
  let rs := vs.map (enc 3)
  let rd : Arith.Table ℕ := ⟨7,8,9,10,11,12,0⟩
  let wr : Arith.Table ℕ := ⟨7,8,9,10,11,12,2⟩
  let idx := (List.replicate j (put 8 true)).foldr Flow.seq .nop
  let F := Flow.seq (Arith.readFlow rd) (Flow.seq (Arith.negFlow u)
    (Flow.seq idx (Arith.writeFlow wr)))
  let s := storeOf [(7,rs.flatten),(8,unary i),(9,unary 3)]
  match runFlowA F 13 1000 s with
  | some t => t 7 == (rs.set j (enc 3 (-vs.getD i 0))).flatten && t 9 == unary 3 &&
      (List.range 13).all (fun k => k == 7 || k == 9 || t k == [])
  | none => false

/-- The determinant by expansion along the first row. -/
def laplace : ℕ → List (List ℤ) → ℤ
  | 0, _ => 1
  | n+1, rows => match rows with
    | [] => 1
    | row :: rest => ((List.range (n+1)).map fun j =>
        (-1 : ℤ) ^ j * row.getD j 0 * laplace n (rest.map fun r => r.eraseIdx j)).sum

/-- The determinant flow on the square matrix `A` at width `W+1`, with its stacks
numbered by constructor. The word must be that of the expansion along the first row,
and every other stack must be restored. -/
def testDetFlow (W : ℕ) (A : List (List ℤ)) : Bool :=
  let m := A.length
  let r : Det.Reg → ℕ := Det.Reg.ctorIdx
  let e : ℕ → ℕ → ℤ := fun i j => (A.getD i []).getD j 0
  let s := storeOf [(r .size,unary m),(r .wid,unary (W+1)),(r .tab,(Det.records m W e).flatten)]
  let F := Det.detFlow r
  let ks := List.range 34
  match simulateC ks 64 (flowProg F) (Det.detTicks m W / 64 + 2) 0
      (some (F.entry some none),(ks.map s).toArray) with
  | some (t,n) => n == Det.detTicks m W && n ≤ Det.detCost m W &&
      t (r .acc) == enc (W+1) (laplace m A) &&
      (List.range 34).all (fun k => k == r .acc || t k == s k)
  | none => false

def minorIdx : Minor.Reg → ℕ
  | .det x => 40 + x.ctorIdx
  | x => x.ctorIdx

def gridIdx : Grid.Reg → ℕ
  | .minor x => minorIdx x
  | x => 80 + x.ctorIdx

/-- The rational matrix of integer rows, with the columns numbered as in the alphabet. -/
def ratOf (rows : List (List ℤ)) (r : ℕ) : Fin rows.length → Alphabet r → ℚ :=
  fun k a => ((rows.getD k []).getD (number r a) 0 : ℚ)

def tableOf (rows : List (List ℤ)) : ℕ → ℕ → ℤ := fun q p => (rows.getD q []).getD p 0

/-- The minor sweep on integer rows with `c` columns at width `W+1`. It must count
no failure exactly when the executable test accepts the matrix, and restore every
stack but the failure count. -/
def testMinors (W c : ℕ) (rows : List (List ℤ)) : Bool :=
  let M := rows.length
  let r := minorIdx
  let s := storeOf [(r .Mz,unary M),(r .Cn,unary c),(r (.det .wid),unary (W+1)),
    (r .Ptab,(Minor.pTable M c W (tableOf rows)).flatten)]
  let F := Minor.minors r
  let ks := List.range 80
  let ticks := Minor.minorsTicks M c W (tableOf rows)
  match simulateC ks 64 (flowProg F) (ticks / 64 + 2) 0
      (some (F.entry some none),(ks.map s).toArray) with
  | some (t,n) => n == ticks && n ≤ Minor.minorsCost M c W &&
      n + (t (r .Bad)).length == Minor.minorsFixed M c W +
        Minor.visitsSum (tableOf rows) c M (Minor.inspection W) &&
      (t (r .Bad) == []) == Exec.test (ratOf rows c) &&
      (List.range 80).all (fun k => k == r .Bad || t k == s k)
  | none => false

/-- The grid filter on integer rows `D` and `B` with `c` inactive columns and `G`
grid points. Its bits must be those of the executable filter test at the points
`1` to `G`, the last on top, and every other stack must be restored. -/
def testGrid (W c G : ℕ) (Drows Brows : List (List ℤ)) (h : Brows.length = Drows.length) :
    Bool :=
  let M := Drows.length
  let g := gridIdx
  let s := storeOf [(g (.minor .Mz),unary M),(g (.minor .Cn),unary c),
    (g (.minor (.det .wid)),unary (W+1)),(g .Dt,(Minor.pTable M c W (tableOf Drows)).flatten),
    (g .Bt,(Minor.pTable M c W (tableOf Brows)).flatten),(g .G,unary G)]
  let D := ratOf Drows (c+1)
  let B : Fin M → Alphabet (c+1) → ℚ := fun k a => ratOf Brows (c+1) (Fin.cast h.symm k) a
  let want := ((List.range G).map fun j : ℕ => Exec.pass (c+1) (perturb D B ((j:ℚ)+1))).reverse
  match runFlowA (Grid.filter g) 91 1000000 s with
  | some t => t (g .Mask) == want && (List.range 91).all (fun k => k == g .Mask || t k == s k)
  | none => false

def layoutIdx : Layout.Reg → ℕ
  | .grid x => gridIdx x
  | x => 100 + x.ctorIdx

/-- The tables of the core length `h` at width `W+1`. The flow must lay the zero-one and
power tables and the numbers of slots and types, and restore every other stack. -/
def testTables (h W : ℕ) : Bool :=
  let r := layoutIdx
  let s := storeOf [(r .H,unary h),(r .Wd,unary (W+1)),(r (.grid .G),unary 2)]
  let out := [r .Dt,r .Bt,r .Qc,r .Pc]
  let F := Layout.tables r
  let ks := List.range 130
  let cost := Layout.tablesCost W h
  match simulateC ks 64 (flowProg F) (cost / 64 + 2) 0
      (some (F.entry some none),(ks.map s).toArray) with
  | some (t,n) => n == Layout.tablesTicks W h && n ≤ cost &&
      t (r .Dt) == (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten &&
      t (r .Bt) == (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten &&
      t (r .Qc) == unary (2*h+2) && t (r .Pc) == unary (h*(h+3)) &&
      (List.range 130).all (fun k => out.contains k || t k == s k)
  | none => false

/-- The tables and the grid filter of the empty core order over `n` labels, with `G`
grid points. The bits must be the membership bits of the grid of `Exec.fixed []`. -/
def testGridMask (n W G : ℕ) : Bool :=
  let r := layoutIdx
  let s := storeOf [(r .H,unary 0),(r .Wd,unary (W+1)),(r (.grid .G),unary G)]
  let c : List (Fin n) := []
  let want := ((List.range G).map fun j : ℕ =>
    decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
      (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length))) n)).reverse
  match runFlowA (Layout.gridMask r) 130 (Layout.gridMaskCost W 0 G / 32 + 2) s with
  | some t => t (r (.grid .Mask)) == want
  | none => false

/-- The sizes of the grid for the core length `h` and `n` labels. The flow must lay the
number of grid points and the width, and restore every other stack. -/
def testSizes (h n : ℕ) : Bool :=
  let r := layoutIdx
  let s := storeOf [(r .H,unary h),(r .Nv,unary n)]
  match runFlowA (Layout.sizes r) 130 (Layout.sizesCost h n / 32 + 2) s with
  | some t => t (r (.grid .G)) == unary (Layout.points h n) &&
      t (r .Wd) == unary (Layout.width h n + 1) &&
      (List.range 130).all (fun k => k == r (.grid .G) || k == r .Wd || t k == s k)
  | none => false

/-- The stacks of the controller check: the four ports and the work stacks below 101. -/
def ctrlPorts : List (Port ℕ) :=
  [.source,.size,.value,.output] ++ (List.range 101).map Port.work

/-- The order stage on the ports: its width and table stacks are the size and source
ports, and its other stacks keep the numbers of `loopIdx`. -/
def ctrlReg : Loop.Reg → Port ℕ
  | .width => .size
  | .table => .source
  | x => .work (loopIdx x)

/-- The number of a work stack; the ports proper have number zero. -/
def workIdx : Port ℕ → ℕ
  | .work n => n
  | _ => 0

/-- The arithmetic unit of the controller check, on the work stacks 92 to 98. -/
def stubWiring : Arith.Wiring (Port ℕ) :=
  ⟨.work 92,.work 93,.work 94,.work 95,.work 96,.work 97,.work 98⟩

/-- Push the fixed word `l` onto the stack `A`, its first bit on top. -/
def pushWord {K : Type} (A : Port K) (l : List Bool) : Flow (Port K) :=
  l.reverse.foldr (fun b F => Flow.seq (put A b) F) Flow.nop

/-- Run the controller on `I` with a consumer that adds one per core order at width 8:
the accumulator and the word of one are laid down before the loop, the unit adds the
word of one in each round, and the word of one is dropped after the loop. On a chain
every core order has one extension, so the total is the count. The preparation and
the loop must stay within the summed bound, leave the word of one on the accumulator,
and restore the word of one and every other private stack. The cleanup and the
readout must take exactly the sum of their costs, leave the output port with the
reversed accumulator word of one, and empty every other port. The whole controller
body, the two stages composed, must run from the encoded input to the same final
store in exactly the sum of the two stage counts. -/
def testController (I : Input) : Bool :=
  let r := ctrlReg
  let Acc : Port ℕ := .work 90
  let W := 8
  let pre := Flow.seq (pushWord Acc (enc W 0)) (pushWord (.work 91) (enc W 1))
  let round := Arith.incrFlow stubWiring (.work 91) Acc (.work 99) (.work 100)
  let post := dropAll (.work 91)
  let F := Ctrl.bodyOf r Acc pre round post
  let s : Store (Port ℕ) := start I
  let own := ctrlPorts.filter (fun k => k == Acc || k == Port.work 91 || 92 ≤ workIdx k)
  match simulateC ctrlPorts 32 (flowProg (Flow.seq pre (Loop.ordersFlow r round))) 1000000 0
      (some ((Flow.seq pre (Loop.ordersFlow r round)).entry some none),(ctrlPorts.map s).toArray) with
  | some (t,m) =>
      m ≤ (enc W 0).length + (enc W 1).length + Loop.ordersCost I (9*W+9) ∧
      t Acc == enc W 1 && t (.work 91) == enc W 1 &&
      own.all (fun k => k == Acc || k == Port.work 91 || t k == []) &&
      ctrlPorts.all (fun k => own.any (fun k' => k' == k) || t k == s k) &&
      match simulateC ctrlPorts 32 (flowProg (Flow.seq post (.seq (dropAll (r .table))
          (.seq (dropAll (r .width)) (moveAll Acc Port.value))))) 100 0
          (some ((Flow.seq post (.seq (dropAll (r .table))
            (.seq (dropAll (r .width)) (moveAll Acc Port.value)))).entry some none),
            (ctrlPorts.map t).toArray) with
      | some (u,m') => m' == (W+1) + (comparisonBits I).length + 1 + (I.n+1) + (W+1) ∧
          u Port.value == (enc W 1).reverse &&
          ctrlPorts.all (fun k => k == Port.value || u k == []) &&
          match simulateC ctrlPorts 32 (flowProg F) 1000000 0
              (some (F.entry some none),(ctrlPorts.map s).toArray) with
          | some (v,m'') => m'' == m + m' && ctrlPorts.all (fun k => v k == u k)
          | none => false
      | none => false
  | none => false

/-- The stacks of the consumer check beyond the controller's: the bit length on 101, the
stage's output on 102, the preparation's scratch on 103, the addition's scratch on 104, the
factorial flow's stacks on 105 to 112, and the stage's own scratch on 113. -/
def consPorts : List (Port ℕ) :=
  ctrlPorts ++ (List.range 13).map fun n => Port.work (101 + n)

/-- Push `k` cells onto `A`. -/
def pushCells (A : Port ℕ) (k : ℕ) : Flow (Port ℕ) :=
  (List.range k).foldr (fun _ F => Flow.seq (put A true) F) Flow.nop

/-- A stub interpolation stage at eight bits. Its width flow lays eight cells down, and its
flow pushes the word of one, which is the interpolation value of every core order of a chain
and of an antichain, whose censuses count every type at most once. -/
def stubInterp : Cons.StageData (Port ℕ) where
  width := fun _ => 8
  widthFlow := pushCells (.work 101) 8
  flow := Arith.oneWord (.work 101) (.work 113) (.work 102)
  widthCost := fun _ => 8
  cost := fun _ => 3*7+7
  scratch := [.work 113]

/-- The term stage of the stub: the stub, then the factorial factor of the census on the
arithmetic unit of the controller check. -/
def stubTerm : Cons.StageData (Port ℕ) :=
  { width := fun _ => 8
    widthFlow := pushCells (.work 101) 8
    flow := Cons.termFlow ctrlReg (.work 101) (.work 102) stubInterp stubWiring
      (.work 105) (.work 106) (.work 107) (.work 108) (.work 109) (.work 110) (.work 111) (.work 112)
    widthCost := fun _ => 8
    cost := Cons.termCost stubInterp
    scratch := [.work 113] }

/-- Run the consumer of the stub's term stage on `I`: the preparation lays the bit length
and the word of zero down, every round on a core order adds the stub's word times the
factorial factor of the census to the accumulator, and the cleanup drops the bit length.
On chains and antichains the total is the count, here `total`. The first stage must stay within the
summed bound, leave the count on the accumulator and the bit length on its stack, and empty
every other private stack.
The cleanup and the readout must take exactly the sum of their costs and leave the value
port with the reversed word of the count. -/
def testConsumer (I : Input) (total : ℕ) : Bool :=
  let r := ctrlReg
  let pre := Cons.preOf stubTerm (.work 101) (.work 103) (.work 90)
  let round := Cons.roundOf stubTerm (.work 102) (.work 90) (.work 104) stubWiring
  let post := Cons.postOf (.work 101)
  let F1 := Flow.seq pre (Loop.ordersFlow r round)
  let F2 := Flow.seq post (.seq (dropAll (r .table))
    (.seq (dropAll (r .width)) (moveAll (.work 90) Port.value)))
  let s : Store (Port ℕ) := start I
  let own := consPorts.filter fun k => 90 ≤ workIdx k
  match simulateC consPorts 32 (flowProg F1) 1000000 0
      (some (F1.entry some none),(consPorts.map s).toArray) with
  | some (t,m) =>
      decide (m ≤ Cons.preCostOf stubTerm I + Loop.ordersCost I (Cons.roundCostOf stubTerm I)) &&
      t (.work 90) == enc 8 total && t (.work 101) == unary 8 &&
      own.all (fun k => k == Port.work 90 || k == Port.work 101 || t k == []) &&
      consPorts.all (fun k => own.any (fun k' => k' == k) || t k == s k) &&
      (match simulateC consPorts 32 (flowProg F2) 100 0
          (some (F2.entry some none),(consPorts.map t).toArray) with
      | some (u,m') => m' == (8+1) + (comparisonBits I).length + 1 + (I.n+1) + (8+1) &&
          (u Port.value == (enc 8 total).reverse) &&
          consPorts.all (fun k => k == Port.value || u k == [])
      | none => false)
  | none => false

/-- Layout registers on their own stacks for the checks of the points stage: the grid
stacks on 200 to 290, the other stacks on 300 to 327, and the core length and the number
of labels on the order stage's own stacks. -/
def ptIdx : Layout.Reg → ℕ
  | .H => loopIdx .size
  | .Nv => loopIdx .width
  | .grid x => 200 + gridIdx x
  | x => 300 + x.ctorIdx

/-- The stacks of the checks of the points stage: the order stage's own stacks, the layout
stacks, the bit length on 400 and the output on 401. -/
def ptPorts : List ℕ :=
  (List.range 10) ++ (List.range 91).map (· + 200) ++ (List.range 28).map (· + 300) ++ [400,401]

/-- The bit length flow of the interpolation stage from `n` labels: it must lay `n²+2` cells
down on the bit length stack, within its bound, and restore every other stack. -/
def testInterpWidth (n : ℕ) : Bool :=
  let F := Points.interpWidthFlow loopIdx ptIdx 400
  let s : Store ℕ := storeOf [(loopIdx .width, unary n)]
  match simulateC ptPorts 32 (flowProg F) (Points.interpWidthCost n / 32 + 2) 0
      (some (F.entry some none),(ptPorts.map s).toArray) with
  | some (t,m) =>
      m ≤ Points.interpWidthCost n && t 400 == unary (Points.interpWidth n) &&
        ptPorts.all (fun k => k == 400 || t k == s k)
  | none => false

/-- The grid stage in the store of a round: from the store of the order stage's only round
on `I`, with the bit length of the interpolation stage on the bit length stack and every
other stack empty, the grid stage must leave the grid store of the round's core order on
the layout stacks, within its bound, and change no other stack. -/
def testGridRound (I : Input) : Bool :=
  let r := loopIdx
  let b : Store ℕ := fun _ => []
  let w := Points.interpWidth I.n
  let s := Cons.staged r I 0 400 w b
  let g := Points.gridded r ptIdx I 0 400 w b
  let F := Layout.gridOf ptIdx
  match simulateC ptPorts 32 (flowProg F) (Layout.gridOfCost (Exec.core I).length I.n / 32 + 2) 0
      (some (F.entry some none),(ptPorts.map s).toArray) with
  | some (t,m) =>
      m ≤ Layout.gridOfCost (Exec.core I).length I.n && ptPorts.all (fun k => t k == g k)
  | none => false

/-- The pairs layer at width `w`: the unit lies on stacks 0 to 6, the left pair on 7 and 8,
the right pair on 9 and 10, the output pair on 11 and 12, the scaling word on 13 and the
scratch stacks on 14 and 15. Every operation must take exactly its cost, leave the words of
the exact integer components on the output pair, keep the stacks it restores, and empty
every other stack. -/
def testPairs (w : ℕ) (x y z v k : ℤ) : Bool :=
  let u : Arith.Wiring ℕ := ⟨0,1,2,3,4,5,6⟩
  let a : Arith.Pair ℕ := ⟨7,8⟩
  let b : Arith.Pair ℕ := ⟨9,10⟩
  let o : Arith.Pair ℕ := ⟨11,12⟩
  let ks : List ℕ := List.range 16
  let s : Store ℕ := storeOf [(7,enc w x),(8,enc w y),(9,enc w z),(10,enc w v)]
  let sa : Store ℕ := storeOf [(7,enc w x),(8,enc w y)]
  let ss : Store ℕ := storeOf [(7,enc w x),(8,enc w y),(13,enc w k)]
  let run (F : Flow ℕ) (c : ℕ) (start : Store ℕ) : Option (Store ℕ) :=
    match simulateC ks 32 (flowProg F) (c / 32 + 2) 0
      (some (F.entry some none),(ks.map start).toArray) with
    | some (t,m) => if m == c then some t else none
    | none => none
  let out (F : Flow ℕ) (c : ℕ) (start : Store ℕ) (n d : ℤ) (kept : List ℕ) : Bool :=
    match run F c start with
    | some t => t 11 == enc w n && t 12 == enc w d &&
        (List.range 16).all (fun i => i == 11 || i == 12 || (kept.contains i && t i == start i) ||
          t i == [])
    | none => false
  out (Arith.pairMul u a b o 14) (Arith.pairMulCost w) s (x*z) (y*v) [] &&
    out (Arith.pairAdd u a b o 13 14 15) (Arith.pairAddCost w) s (x*v+z*y) (y*v) [] &&
    out (Arith.pairNeg u a o 14) (Arith.pairNegCost w) sa (-x) y [] &&
    out (Arith.pairScale u 13 a o 14 15) (Arith.pairScaleCost w) ss (x*k) y [13] &&
    out (Arith.pairMove a o 14) (4*w+4) sa x y [] &&
    out (Arith.pairCopy a o 14 15) (6*w+6) sa x y [7,8]

/-- Feed the four input stacks directly to interpolation. Check its time,
output word and preserved bit length, and require every other stack empty. -/
def testLagrangeOn (k Wp w ticks : ℕ) (cnt tab den pw : List Bool) (v : ℤ) : Bool :=
  let l : Lagrange.Lag ℕ := fun x => Lagrange.Reg.all.idxOf x
  let wd : ℕ := Lagrange.Reg.all.length
  let out : ℕ := Lagrange.Reg.all.length + 1
  let ks : List ℕ := List.range (out + 1)
  let F : Flow ℕ := Lagrange.lagrangeFlow l wd out
  let start : Store ℕ := storeOf
    [(l Lagrange.Reg.cnt, cnt), (l Lagrange.Reg.tab, tab),
     (l Lagrange.Reg.den, den), (l Lagrange.Reg.pw, pw), (wd, unary w)]
  let cost : ℕ := Lagrange.lagrangeCost k Wp w
  match simulateC ks 32 (flowProg F) (cost / 32 + 2) 0
      (some (F.entry some none),(ks.map start).toArray) with
  | some (s, m) => m == ticks && m ≤ cost && s out == enc w v &&
      ks.all fun i => i == out || (if i == wd then s i == unary w else s i == [])
  | none => false

def testLagrange (k Wp w : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (c v : ℤ) : Bool :=
  let sx := decide (Lagrange.lagAccN t a c k k < 0)
  let sy := decide (Lagrange.lagAccD t a c k k < 0)
  let ticks := Lagrange.closedTicks k Wp w sx sy
  ticks == Lagrange.lagrangeTicks k Wp w sx sy &&
    (c != 1 || decide (v ≤ 0) || ticks == Lagrange.positiveTicks k Wp w) &&
    testLagrangeOn k Wp w ticks (unary k) (Lagrange.lagRecords Wp t a k).flatten (enc Wp c) (unary Wp) v

/-- The point reader on the bits `f` of the grid points `1, …, G`, the last on top, with the
current point `G` in unary and a list of points and a count already holding entries. It must
stay within `readerCost G`, prepend the retained points in increasing order as a unary list
and add their number to the count, and empty the bits, the current point, the flag and the
scratch stack. -/
def testReader (G : ℕ) (f : ℕ → Bool) : Bool :=
  let ks : List ℕ := List.range 6
  let F : Flow ℕ := Reader.reader 0 1 2 3 4 5
  let start : Store ℕ := storeOf
    [(0, Reader.bits f G), (1, unary G), (3, ulist [9]), (4, unary 2)]
  let cost : ℕ := Reader.readerCost G
  match simulateC ks 32 (flowProg F) (cost / 32 + 2) 0
      (some (F.entry some none),(ks.map start).toArray) with
  | some (s, m) => m == Reader.readerTicks G (Reader.kept f G) && m ≤ cost &&
      s 0 == [] && s 1 == [] && s 2 == [] && s 5 == [] &&
      s 3 == ulist (Reader.kept f G) ++ ulist [9] &&
      s 4 == unary (Reader.kept f G).length ++ unary 2
  | none => false

namespace Positive
open SampleSweep
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Scalar ports and all work stacks through the last determinant temporary. -/
def observed : List SampleSweep.Reg :=
  let ports : List SampleSweep.Reg :=
    [.a,.b,.c,.d,.e,.f,.g,.pw,.base,.point,.save,.one,.z,.tmp,.aux,.total,
      .source,.idx,.den,.tab,.samples,.mask,.grid,.size,.core,.counts]
  ports ++ (List.finRange 73).map fun i => SampleSweep.Reg.work ⟨i.val,by omega⟩

/-- Time a standalone flow up to its exit label. -/
def runObserved (F : Flow SampleSweep.Reg) (cost : ℕ) (s : Store SampleSweep.Reg) :
    Option (Store SampleSweep.Reg × ℕ) :=
  let ks := observed
  simulateC ks 64 (flowProg F) (cost / 64 + 2) 0 (some (F.entry some none),(ks.map s).toArray)

def check (F : Flow SampleSweep.Reg) (cost : ℕ) (s target : Store SampleSweep.Reg) : Bool :=
  match runObserved F cost s with
  | some (v,ticks) => ticks ≤ cost && observed.all (fun k => v k == target k)
  | none => false

def initial (l : List (SampleSweep.Reg × List Bool)) : Store SampleSweep.Reg :=
  fun k => ((l.find? (·.1 == k)).map (·.2)).getD []

def dot (h p t : ℕ) (m : List ℕ) (x : List ℤ) (expected : ℤ) : Bool :=
  let s := initial [(.pw,unary 7),(.core,unary h),(.z,enc 7 t),(.work 4,ulist m),
    (.work 10,unary m.length),(.work 11,unary p),(.work 25,cellWords 7 (x ++ [-1,23]))]
  let cost := Dot.cost 6 h m.length p m.sum
  let target := Function.update s .a (enc 7 expected)
  match runObserved Dot.program cost s with
  | some (v,n) => n == Dot.ticks 6 h p m.get && n ≤ cost &&
      observed.all (fun k => v k == target k)
  | none => false

def shiftedDot : Bool :=
  let bank : List ℤ := [5,-1,0,2,7,4,6,3,-2,4,1,-1,8,9,10,-3,1,1,1,1,-1,23]
  let s := initial [(.pw,unary 7),(.core,unary 1),(.z,enc 7 3),(.work 4,ulist [1,1,2,1]),
    (.work 10,unary 4),(.work 11,unary 1),(.work 25,cellWords 7 bank),(.work 19,ulist [3]),
    (.work 40,unary 1),(.work 41,enc 7 10),(.work 42,enc 7 (-4)),(.work 44,unary 2)]
  check Dot.atOffset (Dot.offsetCost 6 1 4 1 5) (Function.update s (.work 3) (ulist [2]))
    (Function.update s .a (enc 7 51))

/-- Compare the arithmetic table clock with both determinant runs.
Use integer cofactors to check both words even after truncation. -/
def tableClock (w i : ℕ) (A B : List (List ℤ)) : Bool :=
  let n := A.length
  let z := initial [(.pw,unary (w+1)),(.work 37,unary i),(.work 24,[false,true])]
  let start := SystemTables.prepared z n w (tableOf A) (tableOf B)
  let target := Function.update (Function.update z .a (enc (w+1) (laplace n B)))
    .b (enc (w+1) ((i+1 : ℤ) * laplace n A))
  match runObserved SystemTables.finish (SystemTables.finishTicks n w i) start with
  | none => false
  | some (u,c) => c == SystemTables.finishTicks n w i &&
      SystemTables.afterTables w i start == c + quotientTicks w u &&
      observed.all (fun k => u k == target k)

/-- Distinguish rows from columns using one bit per record. -/
def nonzeroBit (src dst : SampleSweep.Reg) : Flow SampleSweep.Reg :=
  .step (.take src fun
    | none => .put dst false (.jump ())
    | some b => .put src b (.put dst true (.jump ())))

def traversal : Bool :=
  let s := initial [(.work 3,ulist [0,1]),(.work 10,unary 1),(.work 11,unary 2),
    (.work 19,ulist [2,3]),(.work 25,cellWords 1 [1,0,1]),(.work 37,unary 1)]
  let emit := Flow.seq (nonzeroBit (.work 44) (.work 41)) (nonzeroBit (.work 40) (.work 42))
  let result := SystemTables.prepared s 3 0 (fun i _ => if i = 0 then 0 else 1)
    (fun _ j => if j = 0 then 0 else 1)
  check (SystemTables.produce emit)
    (SystemTables.measureCost 1 2 + SystemTables.populateCost 3 2) s result

/-- The two determinants are -5 and -20. Stack 37 holds the previous level 1. -/
def determinants : Bool :=
  let s := initial [(.pw,unary 7),(.work 3,ulist [0,1]),(.work 25,cellWords 7 [-2,4,7]),
    (.work 26,cellWords 7 [6]),(.work 37,unary 1)]
  let v := SystemTables.prepared s 2 6 (tableOf [[1,2],[3,1]]) (tableOf [[4,2],[12,1]])
  let result := Function.update (Function.update s .a (enc 7 (-20))) .b (enc 7 (-10))
  check SystemTables.finish (SystemTables.finishCost 2 6 1) v result

def replacePrefix : Bool :=
  let old := [true,false,true,true,false,false]
  let fresh := [false,true,false,false,true,true]
  let tail := [false,true,true]
  let s := initial [(.work 25,old ++ tail),(.work 26,fresh),(.work 37,unary 2)]
  check replaceBank (3*fresh.length+2) s
    (Function.update (Function.update s (.work 25) (fresh ++ tail)) (.work 26) [])

/-- Test a signed coordinate without entering a positive child. Rewind
its stack frame and remove the delimiter above an older suspended bit. -/
def routeClock (w : ℕ) (x : ℤ) : Bool :=
  let W := w+1
  let s := initial [(.pw, unary W), (.work 0, enc W x ++ enc W (-1)),
    (.work 11, unary 2), (.work 20, enc W 1), (.work 22, [false,true])]
  let target := Function.update (Function.update s (.work 22) [true]) .total
    (if x < 0 then enc W 0 else [])
  let ticks := nextTicks w x + (if x < 0 then 3*W+2 else 0) + (4*w+9+1)
  match runObserved (.seq (nextCoordinate .nop) rewind) ticks s with
  | some (v, m) => m == ticks && observed.all (fun k => v k == target k)
  | none => false

def levelCount (l : ℕ) : Bool :=
  let s := initial [(.pw,unary 6),(.work 20,enc 6 (l+1 : ℤ) ++ enc 6 (-9))]
  let target := Function.update s (.work 36) (unary l)
  match runObserved prepareLevels (prepareLevelCost 5 l) s with
  | some (v, ticks) => ticks == prepareLevelTicks 5 l && observed.all (fun k => v k == target k)
  | none => false

/-- The compressed rank of [1,1] is four. Slot one gives column nine. -/
def selected (p : ℕ) : Bool :=
  let s := initial [(.work 3,ulist [1,1]),(.work 10,unary 2),(.work 11,unary 2),
    (.work 19,ulist [3,1]),(.work 25,enc 5 (-4)),(.work 34,unary 1),
    (.work 40,unary p),(.work 41,[false,true]),(.work 42,[true,false]),
    (.work 43,unary 2),(.work 44,unary 7),(.work 45,unary 4),(.work 52,[false,true])]
  let result := Function.update (Function.update s (.work 41) [true,false,true])
    (.work 42) [decide (p ≠ 9),true,false]
  check (SystemTables.emitPair (put .a true) (put .a false))
    (SystemTables.pairCost 2 2 1 1 1) s result

def indices (M r n p q : ℕ) (col row : List ℕ) (slot tag : ℕ) : Bool :=
  let s := initial [(.work 10,unary M),(.work 11,unary r),(.work 19,ulist [1,3]),
    (.work 40,unary p),(.work 41,enc 5 (-7)),(.work 42,enc 5 8),(.work 44,unary q)]
  let v := Function.update (Function.update s (.work 57) (ulist col)) (.work 58) (unary slot)
  let result := Function.update (Function.update v (.work 54) (ulist row)) (.work 55) (unary tag)
  check SystemTables.readBoth (SystemTables.bothCost M r n) s result

def bumpIndex : Bool :=
  let s := initial [(.work 54,ulist [1,0,1]),(.work 55,unary 3),
    (.work 57,ulist [1,1,1]),(.work 58,unary 2),(.work 59,unary 1)]
  let result := Function.update (Function.update s (.work 54) (ulist [1,1,1])) (.work 59) []
  check SystemTables.bumpRow (2*(3*(2*3+3+1)+3+2)+3+2) s result

/-- The mock arithmetic body consumes the row and returns the dot word unchanged. -/
def indexedSum : Bool :=
  let bank : List ℤ := [5,-1,0,2,7,4,6,3,-2,4,1,-1,8,9,10,-3,1,1,1,1,-1,23]
  let s := initial [(.pw,unary 7),(.core,unary 1),(.z,enc 7 3),(.work 4,ulist [1,1,2,1]),
    (.work 3,ulist [4]),(.work 10,unary 4),(.work 11,unary 1),(.work 25,cellWords 7 bank),
    (.work 19,ulist [3]),(.work 40,unary 1),(.work 41,enc 7 10),(.work 42,enc 7 (-4)),
    (.work 44,unary 14)]
  let body : Flow SampleSweep.Reg := .seq (dropAll (.work 54)) (dropAll (.work 55))
  let cost := SystemTables.suspendCost 4 1 +
    SystemTables.rightCost 4 1 20 (Dot.offsetCost 6 1 4 1 5) + 9
  check (SystemTables.withIndices SystemTables.readRight body) cost s
    (Function.update s .a (enc 7 51))

def pairedCost (w h M r S n : ℕ) : ℕ :=
  let c := SystemTables.suspendCost M r
  let entry := c + SystemTables.bothCost M r n + SystemTables.ordinaryCost w h M r S
  let rhs := c + SystemTables.rightCost M r n (Dot.offsetCost w h M r S) +
    SystemTables.scaledCost w h M r
  SystemTables.pairCost M r (w+1) entry rhs

/-- Two inactive coordinates. The bank block at [1,0] is [4,5] and
the active column is [3,25], so its dot product is 399. The signed
targets are in reverse order. Replacement is at [1,1], slot one. -/
def pairedRecord (p q : ℕ) (ordinary second : ℤ) : Bool :=
  let bank : List ℤ := [2,-3,4,5,1,7,6,-2,8,-9,10,11,-13,17]
  let s := initial [(.pw,unary 7),(.core,unary 1),(.z,enc 7 3),(.work 4,ulist [2,3]),
    (.work 0,cellWords 7 [5,-3]),(.work 3,ulist [1,1]),(.work 10,unary 2),(.work 11,unary 2),
    (.work 19,ulist [2,3]),(.work 25,cellWords 7 bank),(.work 26,cellWords 7 [-5,1]),
    (.work 34,unary 1),(.work 37,unary 2),(.work 52,[false,true])]
  let a := enc 7 (-11)
  let b := enc 7 21
  let v := SystemTables.place s p q [true] [false,true] a b
  let target := SystemTables.place s p q [true] [false,true] (enc 7 ordinary ++ a) (enc 7 second ++ b)
  check SystemTables.pairedFlow (pairedCost 6 1 2 2 5 12) v target

/-- Run the real entry through paired traversal, both determinants
and division. For one slot, m=2, both entries of D equal 2. At level
one the old coefficients are 48 and 6. The next shifted cell is 24. -/
def solvedCell : Bool :=
  let s := initial [(.pw,unary 10),(.core,unary 1),(.z,enc 10 2),(.work 4,ulist [2]),
    (.work 0,cellWords 10 [1]),(.work 3,ulist [1]),(.work 10,unary 1),(.work 11,unary 1),
    (.work 19,ulist [3]),(.work 25,cellWords 10 [48,6,-4]),(.work 26,cellWords 10 [7]),
    (.work 37,unary 1)]
  let build := SystemTables.produce SystemTables.pairedFlow
  let cost := SystemTables.measureCost 1 1 + SystemTables.populateCost 2 (pairedCost 9 1 1 1 2 2)
  let target := SystemTables.prepared s 2 9 (tableOf [[1,-2],[0,4]]) (tableOf [[1,384],[0,192]])
  let ticks := SystemTables.writerTicks 9 1 1 1 0 (fun _ : Fin 1 => 2) ⟨0,by decide⟩
  let exactBuild := match runObserved build cost s with
    | some (v,n) => n == ticks && n ≤ cost && observed.all (fun k => v k == target k)
    | none => false
  let det := fun t => SystemTables.baseDet 1 1 t (fun _ : Fin 1 => 2) (by decide)
  let row := (List.range 4).map fun j => Differences.difference j det 2
  exactBuild && row == [4,2,0,0] &&
    check SystemTables.pairedCell
      (cost + SystemTables.finishCost 2 9 1 + finishCellCost 9) s
      (Function.update s .total (enc 10 24))

/-- Make the body duration depend on the digits. Include the empty
alphabet, an all-zero sweep and tuples rejected by the degree test. -/
def offsetClock (M r : ℕ) : Bool :=
  let s := initial [(.work 10,unary M),(.work 11,unary r),(.work 25,[false,true])]
  let body := Flow.seq (copyAll (SampleSweep.Reg.work 3) (.work 21) (.work 23))
    (dropAll (.work 21))
  let ticks := bankTicks M r fun j => 3*((Odometer.tuple M r j).sum+r)+3
  match runObserved (bankSweep body) ticks s with
  | some (v,n) => n == ticks && observed.all (fun k => v k == s k)
  | none => false

def signedCell (q y : ℤ) : Bool :=
  let s := initial [(.a,enc 7 (q*y)),(.b,enc 7 y)]
  let target := initial [(.total,enc 7 q)]
  match runObserved finishCell (finishCellCost 6) s with
  | some (v,n) => n == quotientTicks 6 s && observed.all (fun k => v k == target k)
  | none => false

/-- Start with the unshifted scalar 4 and initial bank [6,1]. Preserve
the caller's active word, scalar and bank suffixes across the whole loop. -/
def finishedFrame (steps : ℕ) (answer : ℤ) (expected : ℕ) : Bool :=
  let base := initial [(.pw,unary 12),(.core,unary 1),(.z,enc 12 2),(.work 4,ulist [2]),
    (.work 0,cellWords 12 [1]),(.work 10,unary 1),(.work 11,unary 1),
    (.work 19,ulist [3]),(.work 20,cellWords 12 [(steps : ℤ)+1,-5]),
    (.work 24,cellWords 12 [-13]),(.work 25,cellWords 12 [7,-1])]
  let v := Function.update base (.work 24) (cellWords 12 [4,-13])
  let s := Function.update v (.work 25) (cellWords 12 [6,1,7,-1])
  let F : ℕ → (Alphabet 1 → ℕ) → Fin 1 → ℤ := fun i x _ =>
    let rows : List (List ℤ) := [[6,1],[48,6],[240,24]]
    (rows.getD i []).getD (x (.inr ())) 0
  let build := SystemTables.measureCost 1 1 + SystemTables.populateCost 2 (pairedCost 11 1 1 1 2 2)
  let cost := max (build + SystemTables.finishCost 2 11 steps) (Dot.cost 11 1 1 1 2)
  let ticks := pairedFinishTicks (M := 1) (r := 1) cost 11 steps 1 (fun _ => 2) v F
  let target := Function.update base .total (enc 12 answer)
  let direct := SampleSweep.Clock.arithmeticFinish 11 1 2 steps
    (fun _ : Fin 1 => 2) (fun _ : Alphabet 1 => 1)
  let cap := operandCap 1 1 11 steps cost
  match runObserved SystemTables.pairedFinish cap s with
  | some (u,n) => n == ticks && n == direct && n == expected && n ≤ cap && observed.all (fun k => u k == target k)
  | none => false

/-- A one-slot recursive call with active-first targets. No initial
scalar or bank is supplied. Price the same call by the dimension
recurrence, including the caller's preserved stack suffixes. -/
def recursiveFrame (targets : List ℤ) (answer : ℤ) (expected : ℕ) : Bool :=
  let s := initial [(.pw,unary 12),(.core,unary 1),(.z,enc 12 2),(.work 4,ulist [2]),
    (.work 0,cellWords 12 targets),(.work 10,unary 1),(.work 11,unary targets.length),
    (.work 19,ulist [3]),(.work 20,cellWords 12 [-5]),(.work 22,[true,false]),
    (.work 24,cellWords 12 [-13]),(.work 25,cellWords 12 [7,-1])]
  let p := fun i : Alphabet targets.length =>
    targets.reverse.getD (Exec.number targets.length i).val 0
  let unitOk := !(targets.all (fun x => decide (x ≤ 1))) ||
    1 + SampleSweep.Clock.unitVisit 1 1 11 targets.length (fun _ => 2) p true + 2 == expected
  let direct := 1 + SampleSweep.Clock.arithmeticVisit 1 1 11 2 targets.length (fun _ => 2) p true + 2
  let trial := fun fuel => SampleSweep.Clock.capped fuel
    (SampleSweep.Clock.frameTime (M := 1) 1 11 2 targets.length fuel (fun _ => 2) targets s)
  let fuel := 10000000
  let target := Function.update s .total (enc 12 answer)
  match runObserved (childRoute pairedRecursive) fuel s with
  | some (u,n) => unitOk && n == direct && n == expected && n ≤ fuel &&
      (trial 0).isNone && (trial (n-1)).isNone && trial n == some n &&
      observed.all (fun k => u k == target k)
  | none => false

/-- On a nonempty core, replay the recursive part from the packed target.
The remaining cost of the point call must equal the root charge plus t. -/
def shortRoot (u : SampleSweep.Context) (s : Store SampleSweep.Reg)
    (t ticks : ℕ) (answer : List Bool) : Bool :=
  if u.h == 0 then true else
    let cells := Segment.loadRoot u.h 24 u.census (observed.map fun k => (k, s k))
    let start := Replay.store cells
    let target := Function.update start .total answer
    let bare := Replay.store (Segment.isolatedCells u.h u.n 24 u.census t)
    let result := Function.update bare .total answer
    match runObserved Segment.rootFlow ticks start, runObserved Segment.rootFlow ticks bare with
    | some (v,m), some (w,r) =>
        m == r && m + Segment.rootCharge u.h u.n 24 + t == ticks &&
        observed.all (fun k => v k == target k && w k == result k &&
          bare k == (if k == .tab || k == .samples || k == .idx then [] else start k))
    | _, _ => false

/-- Replay each point separately in its actual place in the three-record
table. Reject a wrong numerator or dirty scratch stack by returning zero. -/
def shortPoint (u : SampleSweep.Context) (pairs : List ℤ) : SampleSweep.Measurement :=
  fun t rest out =>
    let base := Function.update (SampleSweep.bank u 24 3 rest out) .z (enc 24 t)
    let target := Function.update base .total (enc 24 (pairs.getD (2*rest.length+1) 0))
    let s := Function.update base .point (unary t)
    match runObserved pairedSample 20000000 s with
    | none => (0, [])
    | some (v,ticks) =>
      if observed.all (fun k => v k == target k) && shortRoot u s t ticks (v .total)
        then (ticks, v .total) else (0, [])

/-- Check the emitted pairs independently of lagRecords, then pass the
actual stacks to the interpolation flow. Both constant coefficients are
one, before weighting by the factorials of the census entries. -/
def maskToCoefficient (u : SampleSweep.Context) (G : ℕ) (keep : ℕ → Bool)
    (pairs : List ℤ) : Bool :=
  let s := masked u 24 G keep
  let target := Function.update (SampleSweep.bank u 24 3 [] (cellWords 24 pairs)) .den (enc 24 1)
  let ts := Reader.kept keep G
  let times := solveLog (shortPoint u pairs) 24 ts.reverse []
  match runObserved pairedSweep 20000000 s with
  | none => false
  | some (v,ticks) =>
    ticks ≤ 20000000 && observed.all (fun k => v k == target k) &&
      times.length == 3 && times.all (fun a => a != 0) &&
      ticks == sweepCharge G 24 ts.length ts.sum + times.sum &&
      testLagrangeOn 3 24 8 (Lagrange.lagrangeTicks 3 24 8 true true) (v .idx) (v .tab) (v .den) (v .pw) 1

def emptyCoreSweep : Bool :=
  maskToCoefficient ⟨0,2,[2]⟩ 3 (fun _ => true) [1,13,2,39,3,79]

def chainSweep : Bool :=
  maskToCoefficient ⟨2,2,[1,1] ++ List.replicate 9 0⟩ 4 (fun i => decide (0 < i))
    [2,9661,3,21547,4,38137]

/-- No copying between the sample program and Lagrange. Supply a short
all-pass mask and a 24-bit pair width. Include layout cleanup and leave
the controller's source and accumulator sentinels intact. -/
def wiredAntichain (n : ℕ) : Bool :=
  let u : SampleSweep.Context := ⟨0,n,[n]⟩
  let G := n+1
  let w := Points.interpWidth n
  let outer : Store Bus := fun
    | .source => [false,true,false]
    | .work .wd => unary w
    | .work .acc => [true,false]
    | _ => []
  let start := wire.embed outer (Function.update (loaded u G (fun _ => true)) .pw (unary 24))
  let target := Function.update (wire.embed outer (SampleSweep.bank u 0 0 [] [])) (.work .out) (enc w 1)
  let extra : List Bus := [.source,.work .wd,.work .out,.work .acc,.work .spare]
  let ks := (extra ++ observed.map wire.map ++ Lagrange.Reg.all.map lag).eraseDups
  let F := pairedReconstruction .nop
  let budget := cleanCost 0 n + Reader.readerCost G +
    SampleSweep.cost 23 G (emptyCost 23 n G + 1) + Lagrange.lagrangeCost G 24 w
  match simulateC ks 64 (flowProg F) (budget / 64 + 2) 0
      (some (F.entry some none),(ks.map start).toArray) with
  | some (v,ticks) => ticks ≤ budget && ks.all fun x => v x == target x
  | none => false

/-- Exercise the actual entry label, header, width flow and zero word
before the controller starts its cover scan. -/
def productionStart (I : Input) : Bool :=
  let w := Points.interpWidth I.n
  let ticks := I.n+1 + (Points.interpWidthCost I.n + 3*w + 2)
  let initialStore : Store Bus := slots (encodeInput I) [] [] []
  match simulate pairedCode ticks (some .header, initialStore) with
  | (some (.body _), s) =>
      s .source == comparisonBits I && s .size == unary I.n &&
      s (.work .wd) == unary w && s (.work .acc) == enc w 0 &&
      s (.work .spare) == [] && s .value == [] && s .output == [] &&
      [Layout.Reg.X, .D, .T].all fun x => s (layout x) == []
  | _ => false

/-- The production readout is still running after the last bit.
One more transition must leave the machine halted. -/
def productionEnd (w x : ℕ) : Bool :=
  let s : Store Bus := slots [] [] (enc w x).reverse []
  let finish := simulate pairedCode w (some .trim, s)
  match finish.1, simulate pairedCode 1 finish with
  | some _, (none, t) =>
      t .output == encodeCount x && t .value == [] && t .source == [] && t .size == []
  | _, _ => false

/-- Registers touched by the order loop, the two word builders and
the mounted sweep in the short runs below. -/
def controllerPorts : List Bus :=
  let ports : List Bus := [.source,.size,.value,.output,.work .wd,.work .out,.work .acc,
    .work .spare,layout .X,layout .D,layout .T]
  let cover : List Cover.Reg :=
    [.width,.table,.counts,.iC,.jC,.vC,.flag,.core] ++ Cover.scratch
  let census : List Census.Reg :=
    [.core,.width,.table,.word,.size,.census,.vertex,.bit,.count] ++ Census.scratch
  let regs : List Loop.Reg := [.core,.width,.table,.word,.bound,.size,.census,.E,.T,.F,
    .P,.P',.X,.Y,.X',.Y',.R,.Bad,.C',.I',.T',.Rf,.Ra,.Rs,.size']
  (ports ++ observed.map wire.map ++ Lagrange.Reg.all.map lag ++ regs.map loop ++
    cover.map (fun x => loop (Loop.coverReg x)) ++
    census.map (fun x => loop (Loop.cenReg x))).eraseDups

/-- Start with the encoded input alone. Substitute a short mask and
24-bit width for the two expensive builders. Compute all samples, the
coefficient and the factorial-weighted answer on the controller stacks. -/
def shortAntichain (n : ℕ) : Bool :=
  let I := antichainInput n
  let G := n+1
  let w := Points.interpWidth n
  let stage := Flow.seq (pushWord (slot .grid) (unary G))
    (.seq (pushWord (slot .mask) (Reader.bits (fun _ => true) G))
      (.seq (pushWord (slot .pw) (unary 24)) (pairedReconstruction .nop)))
  let program := framed (controllerEntry stage) (controllerWith stage).body
  let s : Store Bus := slots (encodeInput I) [] [] []
  -- The five cleanup loops each inspect one empty stack.
  let interp := 2*G + 24 + 5 + Reader.readerCost G +
    SampleSweep.cost 23 G (emptyCost 23 n G + 1) + Lagrange.lagrangeCost G 24 w
  let round := interp + (n+2)*(16*w+23+Routines.mulCost w) + 8*w+8
  let budget := Loop.ordersCost I round + (9*n*n+9*n+27)
  let ks := controllerPorts
  match simulateC ks 64 program (budget / 64 + 2) 0 (some .header, (ks.map s).toArray) with
  | some (t,ticks) =>
      -- simulateC discounts the last instruction. Here it is the actual halt.
      decide (ticks+1 ≤ budget) && t .output == encodeCount n.factorial &&
        ks.all fun x => x == Port.output || t x == []
  | none => false

/-- Match the first successful power of two, including when the
transition count itself is a power of two. -/
def checkLevel (name : String) (level steps : ℕ) : IO Unit := do
  unless decide (steps ≤ 2^level ∧ (level = 0 ∨ 2^(level-1) < steps)) do
    throw <| IO.userError s!"wrong doubling level for {name}"
  IO.println s!"Automatic {name} level {level} transitions {steps}."

/-- Run the actual machine from its header, checking every stack.
Replay one transition short and consume the last transition separately. -/
def checkHalt (name : String) (I : Input) (answer fuel : ℕ) : IO Unit := do
  let input := encodeInput I
  let expected := encodeCount answer
  let start := Replay.initial Private input
  let r := Replay.run adaptiveCode fuel (some .header) start
  let used := fuel - r.1
  unless Replay.accepts r expected && decide (used > 0) do
    throw <| IO.userError s!"{name} failed within {fuel} transitions"
  let last := Replay.run adaptiveCode (used-1) (some .header) start
  let afterHalt := Replay.run adaptiveCode 1 last.2.1 last.2.2
  unless last.1 == 0 && last.2.1.isSome && afterHalt.1 == 0 && Replay.accepts afterHalt expected do
    throw <| IO.userError s!"{name} failed at the halt boundary"
  -- Wrong answers and writes to a distant scratch stack must be visible.
  let dirty := Replay.write (slot (.work 511)) [true] r.2.2
  if Replay.accepts r (false :: expected) || Replay.accepts (r.1,r.2.1,dirty) expected then
    throw <| IO.userError "replay accepted a wrong word or a dirty stack"
  let report := Segment.automatic I
  unless report.result.cuts.isEmpty && report.result.word == expected && report.result.last == used do
    throw <| IO.userError s!"automatic replay disagrees with literal execution for {name}"
  unless Segment.adaptiveTicks I == used do
    throw <| IO.userError s!"adaptive shortcut time disagrees with execution for {name}"
  checkLevel name report.level used
  IO.println s!"Full {name} returned {answer} in {used} of {fuel} transitions."

/-- Compare the scalar clocks with the original arithmetic sums. The
adaptive halt checks below separately execute that program. -/
def antichainClocks : IO Unit := do
  for n in List.range 10 do
    let I := antichainInput n
    let p := Segment.antichainPaired n
    let a := Segment.antichainAdaptive n
    unless Segment.pairedTicks I == p && Segment.adaptiveTicks I == a &&
        2*p == Segment.antichainPolynomial n + 2*Segment.antichainSurcharge n do
      throw <| IO.userError s!"antichain clock mismatch on {n} labels"
    IO.println s!"Antichain n {n} paired {p} adaptive {a}."

def fullAntichain (n : ℕ) : IO Unit := do
  let input := encodeInput (antichainInput n)
  unless input == antichain n do
    throw <| IO.userError s!"antichain {n} encoding"
  checkHalt s!"antichain {n}" (antichainInput n) n.factorial (emptyBudget n)

/-- Reverse the comparison so that accepting the numerical ordering
of the labels without reading the matrix would give the wrong order. -/
def reverseEdge : Input where
  n := 2
  ltTable i j := decide (j < i)
  irrefl i := by simp
  trans := by simp only [decide_eq_true_eq]; exact fun h k => lt_trans k h

/-- Each core must exhaust the labels. Compare the candidate count
with a literal answer before running the program from the encoded bits. -/
def fullCore (name : String) (I : Input) (answer : ℕ) : IO Unit := do
  unless (Exec.core I).length == I.n && (Exec.candidates I).card == answer do
    throw <| IO.userError s!"{name} core or reference answer"
  checkHalt name I answer (fullBudget I.n)

/-- A single edge and two isolated labels of the same interval type. -/
def twins : Input where
  n := 4
  ltTable i j := decide (i < j ∧ j.val < 2)
  irrefl i := by simp
  trans := by
    intro i j k hij hjk
    simp only [decide_eq_true_eq] at *
    exact ⟨lt_trans hij.1 hjk.1, hjk.2⟩

/-- Query the last original sample and recover the coefficient separately.
Print the bit length of the unary allocation size without making the word. -/
def convolution (name : String) (I : Input) (answer : ℕ) : IO Unit := do
  let h := (Exec.core I).length
  let j := if h == 0 then 0 else 1
  unless Loop.valid I j && (Exec.candidates I).card == 1 do
    throw <| IO.userError s!"{name} requires one valid core order"
  let G := Layout.points h I.n
  let W := Reader.pairWidth h I.n
  let point := directValue I j G
  let value := ConvolutionReplay.orderValue (Points.order I j)
  unless point.den == 1 && value.den == 1 &&
      ConvolutionReplay.bits (encodeInput I) == encodeCount answer do
    throw <| IO.userError s!"{name} sample, coefficient or encoded answer"
  IO.println s!"Convolution {name} grid {G} width bits {W.log2+1} last {point.num} coefficient {value.num} count {answer}."

/-- Time the original filter on small tables. The last two probes include
signed wraparound, so use the word semantics even for the zero test. -/
def filterClock (i W c G : ℕ) (D B : List (List ℤ)) : IO Unit := do
  let M := D.length
  let g := gridIdx
  let cells : Replay.Cells ℕ := [(g (.minor .Mz), unary M), (g (.minor .Cn), unary c),
    (g (.minor (.det .wid)), unary (W+1)), (g .G, unary G),
    (g .Dt, (Minor.pTable M c W (tableOf D)).flatten),
    (g .Bt, (Minor.pTable M c W (tableOf B)).flatten)]
  match Replay.flowTrial (Grid.filter g) cells 1000000 with
  | none => throw <| IO.userError "grid filter timeout"
  | some (m, s) =>
    let bits := s (g .Mask)
    unless bits.length == G && (List.range 91).all
        (fun k => k == g .Mask || s k == Replay.store cells k) do
      throw <| IO.userError "grid filter restoration"
    let mask := bits.foldr (fun b a => 2*a + (if b then 1 else 0)) (0 : ℕ)
    unless Segment.measuredFilter M c W G (tableOf D) (tableOf B) == m do
      throw <| IO.userError "isolated minor sweeps disagree with grid filter"
    IO.println s!"Grid filter {i} ticks {m} mask {mask}."

/-- Use the controller's layout on the full sparse store. No grid width,
point count, tables or mask bits are supplied to the program. -/
def gridClocks : IO Unit := do
  for W in List.range 7 do
    for j in List.range (2^(W+1)) do
      let x := (j : ℤ) - 2^W
      for d in [0,1,11] do
        unless Minor.inspection (W+d) x == Minor.inspection W x + d * Minor.negative x do
          throw <| IO.userError "widening changed a signed inspection charge"
  for n in List.range 6 do
    let cells : Replay.Cells Bus := [(layout .Nv, unary n), (layout .H, [])]
    let G := Layout.points 0 n
    let target : Replay.Cells Bus := [(layout .Nv, unary n), (layout .Qc, unary 2),
      (layout .Wd, unary (Layout.width 0 n + 1)), (layout (.grid .G), unary G),
      (layout (.grid .Mask), unary G)]
    match Replay.flowTrial (Layout.gridOf layout) cells 1000000 with
    | none => throw <| IO.userError "empty-core grid timeout"
    | some (m, s) =>
      unless decide (∀ k, s k = Replay.store target k) do
        throw <| IO.userError "empty-core grid output"
      unless Segment.splitGridTicks 0 n == m && Layout.gridInspections 0 n == 2*G &&
          Segment.gridFixed 0 n + Layout.gridInspections 0 n == m do
        throw <| IO.userError "split grid clock or constant minors"
      IO.println s!"Grid h 0 n {n} ticks {m}."
  filterClock 0 6 1 4 [[1],[-2]] [[1],[1]]
  filterClock 1 6 1 3 [[0],[0]] [[1],[2]]
  filterClock 2 3 2 3 [[2,1],[1,-1],[0,1]] [[1,1],[2,4],[3,9]]
  filterClock 3 1 2 2 [[0,0],[0,0]] [[2,1],[0,2]]

/-- Check the full integer mask on the small grids. For h=2 the
separate Python minor enumeration supplies the prediction that only
point one fails. Print every digit of the resulting arithmetic clock. -/
def reconstructionClocks : IO Unit := do
  for h in [0, 2] do
    let sizes := if h == 0 then List.range 6 else [2,3,4,5]
    for n in sizes do
      let G := Layout.points h n
      let ticksNow := Layout.sizesTicks h n
      let ticksNext := Layout.sizesTicks h (n+1)
      let bits := Layout.width h n + 1
      unless ticksNext == ticksNow + (2 * types h + 5) &&
          Layout.points h (n+1) == G+1 && Layout.width h (n+1) + 1 == bits + types h do
        throw <| IO.userError "successor grid dimensions or size clock"
      IO.println s!"Sizes h {h} n {n} points {G} bits {bits} ticks {ticksNow} next {ticksNext}."
      let k := if h == 0 then (Reader.tableNodes h n).length else G-1
      let W := Reader.pairWidth h n
      let w := Points.interpWidth n
      let ticks := Lagrange.positiveTicks k W w
      unless decide (4*k^2*W^2 ≤ ticks ∧ ticks ≤ Lagrange.lagrangeCost k W w) do
        throw <| IO.userError "reconstruction clock bounds"
      if h == 0 then
        unless k == G && ticks == reconstructionTicks h n &&
            ticks == Lagrange.lagrangeTicks k W w (Lagrange.denominatorNegative k)
              (Lagrange.denominatorNegative k) do
          throw <| IO.userError "empty-core mask or reconstruction clock"
      IO.println s!"Reconstruction h {h} n {n} retained {k} ticks {ticks}."
      let S := if h == 0 then (Reader.tableNodes h n).sum else G*(G+1)/2-1
      let prep := prepareTicks h n
      let sweep := sweepCharge G W k S
      let setup := if h == 0 then 0 else Segment.rootCharge h n W * k + S
      IO.println s!"Production h {h} n {n} sum {S} cleanup {cleanCost h n} width {prep} sweep {sweep} setup {setup} gridBound {Layout.gridOfCost h n}."

/-- Reverse the only comparison. Its surviving tuple has index two. -/
def reverseIsolated : Input where
  n := 3
  ltTable i j := decide (j < i ∧ i.val < 2)
  irrefl i := by simp
  trans := by
    intro i j k hij hjk
    simp only [decide_eq_true_eq] at *
    exact ⟨lt_trans hjk.1 hij.1, hij.2⟩

/-- Enumerate the entire tuple sweep independently of the proposed cuts.
Check the omitted cost in terms of the original pair width W, using
W² = 64·scale(h)⁶·(n+1)⁶ without allocating the unary width stack. -/
def checkClock (name : String) (I : Input) (ds : List Segment.Cut)
    (expectedDelta expectedBits : ℕ) : IO Unit := do
  let h := (Exec.core I).length
  let indices := (List.range (Loop.rounds I)).filter (Loop.valid I)
  let q := (Exec.candidates I).card
  unless decide (0 < h ∧ h < I.n) && ds.map Segment.Cut.index == indices &&
      indices.length == q do
    throw <| IO.userError s!"wrong order or number of interpolation calls for {name}"
  let delta := ds.length * Segment.offset I
  let omitted := ds.length * callFloor I
  let bits := omitted.log2 + 1
  let W := Reader.pairWidth h I.n
  let L := I.n*I.n + I.n + 1
  unless delta == expectedDelta && bits == expectedBits &&
      omitted * (I.n+1)^6 == 4*q*W^2*L^4 do
    throw <| IO.userError s!"wrong dispatch delta or interpolation floor for {name}"
  let keys := indices.map (Loop.roundCensus I)
  let copies := String.intercalate "," (keys.map fun xs => toString (keys.count xs))
  IO.println s!"Clock {name} calls {q} delta {delta} floor bits {bits} censuses {keys.toFinset.card} copies {copies}."

/-- Start at the actual compiled continuation, with the last output
word supplied by convolution. Check the entire store through halt. -/
def checkReturn {L : Type} {P : Program Bus (Label L)}
    (site : Site P pairedInterpolation) (I : Input) (d : Segment.Cut)
    (last : ℕ) (word : List Bool) : Bool :=
  let run := Segment.exitView site I d
  let short := run (last-1)
  let halted (extra : ℕ) :=
    let r := run (last+extra)
    r.1 == extra && r.2.1.isNone &&
      decide (∀ k, r.2.2 k = slots [] [] [] word k)
  short.1 == 0 && short.2.1.isSome && halted 0 && halted 7

/-- Reconstruct each return independently. Run to the next entry
and check the label and every stack, including the new subtotal. -/
def checkLinks {L : Type} {P : Program Bus (Label L)}
    (site : Site P pairedInterpolation) (I : Input) (extra : ℕ)
    (ds : List Segment.Cut) : Bool :=
  (ds.zip ds.tail).all fun pair =>
    let r := Segment.exitView site I pair.1 (pair.2.steps+extra)
    r.1 == 0 && atInterpolation site r.2.1 &&
      decide (∀ k, r.2.2 k = Segment.before I pair.2 k)

/-- The first search gets only the input. Use its measured distances
to test both sharp cutoffs and the two controllers independently. -/
def segments (name : String) (I : Input) (answer delta bits : ℕ) : IO Unit := do
  let report := Segment.automatic I
  let found := report.result
  let ds := found.cuts
  let last := found.last
  let a := Segment.outside last ds
  unless Segment.outsideTicks I == a do
    throw <| IO.userError s!"controller sum disagrees with segmented time for {name}"
  let b := a + ds.length * Segment.offset I
  let adaptive := Segment.discover adaptiveSite I (Segment.offset I)
  let triples (cs : List Segment.Cut) := cs.map fun d => (d.steps, d.index, d.acc)
  let matchesFound (v : Segment.Schedule) :=
    v.word == found.word && v.last == last && triples v.cuts == triples ds
  unless found.word == encodeCount answer && (Segment.search I a).any matchesFound &&
      (adaptive b).any matchesFound && (Segment.search I (a-1)).isNone &&
      (adaptive (b-1)).isNone do
    throw <| IO.userError s!"schedule or cutoff mismatch for {name}"
  unless stillRunning pairedCode I a && stillRunning adaptiveCode I b do
    throw <| IO.userError s!"halt without interpolation fuel for {name}"
  unless checkLinks pairedSite I 0 ds && checkLinks adaptiveSite I (Segment.offset I) ds do
    throw <| IO.userError s!"return to next call for {name}"
  let some finalCut := ds.getLast? | throw <| IO.userError s!"missing last call for {name}"
  unless checkReturn pairedSite I finalCut last found.word &&
      checkReturn adaptiveSite I finalCut last found.word do
    throw <| IO.userError s!"last return or remaining halt time for {name}"
  let details := String.intercalate "," (ds.map fun d => s!"{d.steps}/{d.index}/{d.acc}")
  checkLevel name report.level a
  IO.println s!"Segments {name} cuts {details} last {last} outside {a}/{b} count {answer}."
  checkClock name I ds delta bits

/-- Test the label separately from the store. In particular a copy
of the exact entry store paired with the wrong label must fail. -/
def rejectCuts : Bool :=
  let I := twoChains 2 1
  let d : Segment.Cut := ⟨2154,1,0⟩
  let r := Replay.run pairedCode d.steps (some .header) (Replay.initial Private (encodeInput I))
  let cut := Segment.atCall pairedSite I
  let dirty := Replay.write (slot (.work 511)) [true] r.2.2
  let go := Segment.check pairedSite I (encodeCount 3) 0
  cut d r && !(cut d (0,some .header,r.2.2)) && !(cut d (0,r.2.1,dirty)) &&
    !(cut { d with acc := 1 } r) && !(cut { d with index := 2 } r) &&
    !(go 2656 [{ d with steps := 2153 }]) && !(go 2656 [{ d with steps := 2155 }]) &&
    !(go 2655 [d]) && !(go 2657 [d]) && !(Segment.check pairedSite I (encodeCount 2) 0 2656 [d])

/-- At width eleven, both 0 and 2048 encode to the same accumulator.
The canonical check must distinguish these natural numbers. Also test
both search budgets one transition below and exactly at the final halt. -/
def searchBoundary : Bool :=
  let I := twoChains 2 1
  let aliasCut : Segment.Cut := ⟨2154, 1, 2048⟩
  let aliasWord := encodeCount 3
  Segment.both I aliasWord 2656 [aliasCut] &&
    !(Segment.canonical I ⟨aliasWord, 2656, [aliasCut]⟩) &&
    (Segment.search I 4809).isNone && (Segment.search I 4810).isSome &&
    (Segment.discover adaptiveSite I (Segment.offset I) 4820).isNone &&
    (Segment.discover adaptiveSite I (Segment.offset I) 4821).isSome

/-- A zero-fuel visit still checks the current label and all stacks.
At the header require exactly the distance to the first call. -/
def seekBoundary : Bool :=
  let I := twoChains 2 1
  let d : Segment.Cut := ⟨0,1,0⟩
  let start := Replay.initial Private (encodeInput I)
  let r := Replay.run pairedCode 2154 (some .header) start
  let v := r.2.2
  let dirty := Replay.write (slot (.work 511)) [true] v
  let look := Segment.seek pairedSite I d
  let same (n : ℕ) (answer : Option (ℕ × Replay.Cells Bus)) :=
    answer.any fun z => z.1 == n && z.2 == v
  same 0 (look 0 r.2.1 v) && (look 0 (some .header) v).isNone &&
    (look 0 r.2.1 dirty).isNone && (look 2153 (some .header) start).isNone &&
    same 0 (look 2154 (some .header) start) && same 9 (look 2163 (some .header) start)

def checkEdgeSelections : IO Unit := do
  let cols := (List.range 1024).map fun j => Minor.picks (Odometer.unrank 2 10 j) 0 10
  let small := cols.filter fun ps => decide (ps.length ≤ 2)
  unless small.length == 56 && small.all Minor.checkEdgeRows do
    throw <| IO.userError "one-edge grid minor certificate"
  let large := cols.filter fun ps => decide (2 < ps.length ∧ ps.length ≤ 6)
  unless large.length == 792 && large.all Minor.checkLargeRows do
    throw <| IO.userError "one-edge large grid minor certificate"
  unless bankTicks 6 2 (fun _ => 39) == 3623 do
    throw <| IO.userError "one-edge level control"
  IO.println "Checked 56 small and 792 large column selections on six rows and the 3623-step level control."

/-- Exercise the arithmetic independently of the reductions in the proof.
The machine indexing and the exact polynomial identity are audited separately. -/
def checkEdgePivots : IO Unit := do
  let indices := List.finRange 168
  let sign := fun (i : Fin 168) (t : ℕ) => Pivot.direction t i
  unless indices.all (fun i => Pivot.checkRow Pivot.cached (Pivot.lower i) (sign i) i) do
    throw <| IO.userError "one-edge triangular certificate"
  let counts := [2,3,4,5].map fun t => (indices.filter (fun i => decide (sign i t < 0))).length
  unless counts == [42,41,42,43] do
    throw <| IO.userError "one-edge paired pivot signs"
  -- Alter only the last pivot. The first mutation deletes its diagonal
  -- weight and the second changes the predicted sign at point three.
  let last : Fin 168 := 167
  let broken := (Pivot.lower last).filter (fun x => x.1 != last)
  let wrong := fun t => if t = 3 then -sign last t else sign last t
  if Pivot.checkRow Pivot.cached broken (sign last) last ||
      Pivot.checkRow Pivot.cached (Pivot.lower last) wrong last then
    throw <| IO.userError "accepted an altered pivot certificate"
  IO.println "Checked all 168 triangular pivot pairs and rejected altered weights and signs."

/-- Compare the arithmetic formula to the actual tuple sum at small orders.
At order 168 use the general and specialized formulas separately. -/
def checkDetPrices : IO Unit := do
  for m in [1,2,3,4,5,6] do
    for w in [0,1,8,666108795] do
      unless Det.detFormula m w == Det.detTicks m w do
        throw <| IO.userError s!"determinant clock mismatch at order {m} and width {w+1}"
  IO.println "Matched 24 determinant clock sums at orders one through six."
  for n in [4,5,6] do
    let W := Reader.pairWidth 2 n
    let d := Det.detFormula 168 (W-1)
    unless d == Segment.edgeDetTime W do
      throw <| IO.userError s!"order-168 determinant clock mismatch on {n} labels"
    IO.println s!"EdgeAdvance n {n} determinant {d} ticks {Segment.edgeFirst W}."

/-- Recover the original signed orientations from a single evaluation
per visit. Compare every component of every batch before reporting it. -/
def checkEdgeInspections : IO Unit := do
  for b in List.range 256 do
    let xs := Minor.Residue.batchCodes b
    let row := (List.range 10).map fun j => (xs.map (Minor.Residue.metric j)).sum
    unless row == (List.range 10).map (Minor.Residue.sample b) do
      throw <| IO.userError s!"grid inspection mismatch in batch {b}"
    let fields := String.intercalate ", " (row.map toString)
    IO.println s!"EdgeVisits batch {b} charges [{fields}]."

/-- Check the signed pairs and the normalized single visits before
reporting the six batch totals, including the field width sum. -/
def checkEdgeTails : IO Unit := do
  for b in List.range 256 do
    unless Minor.Tails.testCodes b do
      throw <| IO.userError s!"invalid nonlinear grid codes in batch {b}"
    let row := (List.range 6).map (Minor.Tails.metric b)
    unless row == (List.range 6).map (Minor.Tails.sample b) do
      throw <| IO.userError s!"nonlinear grid mismatch in batch {b}"
    let fields := String.intercalate ", " (row.map toString)
    IO.println s!"EdgeTails batch {b} charges [{fields}]."

/-- Last 128 values of the polynomial with largest endpoint at each
degree. Exercise both complete blocks and a nonempty scalar prefix. -/
def checkPackedTails : IO Unit := do
  let examples : List (List ℤ × ℕ) := [
    ([0, -9765625, 19683000000000], 6296),
    ([0, -9765625, 19604920000000, 53031075840000000], 8411),
    ([0, 0, -1094259375, 1757625682500000, 1241418966220800000], 10725),
    ([0, -59049, 596488421664, -3400369760169360, -287095137469908480, 4589056187301888000], 12000),
    ([0, 0, -1171875, 1664797598430, -8809260620547240, 1263364227430744320, 6089786321839718400], 14089)]
  for (p, expected) in examples do
    let j : Minor.Tails.Job := ⟨p, 60555141⟩
    unless j.count == expected && j.packed 16 == expected && j.packed 19 == expected &&
        j.interval 0 128 16 == expected && j.interval 0 128 19 == expected &&
        j.slice 0 == expected && j.slice 15 == 0 do
      throw <| IO.userError s!"packed tail mismatch at degree {p.length-1}"
    IO.println s!"EdgePacked degree {p.length-1} width {j.width} final 128 bits {expected}."

def hasCoefficient (I : Input) (d : Segment.Cut) (coefficient : ℕ) (s : Store Bus) : Bool :=
  let expected := Function.update (Segment.before I d) (.work .out)
    (word (I.n*I.n+2) coefficient)
  decide (∀ x, s x = expected x)

/-- The last mark, the empty test and the private halt are distinct.
Compare the entire return store with a word supplied independently. -/
def privateBoundary (I : Input) (d : Segment.Cut) (r coefficient : ℕ) : Bool :=
  let same := hasCoefficient I d coefficient
  let view := Segment.drainView Segment.privateSite I d r
  let pending := view r
  let returned := view (r+1)
  let halted := view (r+2)
  pending.1 == 0 && pending.2.1.any Option.isSome && same pending.2.2 &&
    returned.1 == 0 && returned.2.1.any Option.isNone && same returned.2.2 &&
    halted.1 == 0 && halted.2.1.isNone && same halted.2.2

def privateDrain (I : Input) (d : Segment.Cut) (t r coefficient : ℕ) : Bool :=
  let trial := Segment.drainTrial I d t r
  let finish (fuel : ℕ) := (trial fuel).any fun z => z.1 == t && hasCoefficient I d coefficient z.2
  privateBoundary I d r coefficient &&
    (trial 0).isNone && (trial (t-1)).isNone && finish t && finish (t+7)

/-- Start inside interpolation and follow the original controller all
the way to its own halt, without intercepting another instruction. -/
def controllerDrain {L : Type} {P : Program Bus (Label L)}
    (site : Site P pairedInterpolation) (I : Input) (d : Segment.Cut)
    (r last answer : ℕ) : Bool :=
  let run := Segment.drainView site I d r
  let n := r+1+last
  let short := run (n-1)
  let finish (spare : ℕ) :=
    let z := run (n+spare)
    z.1 == spare && z.2.1.isNone &&
      decide (∀ x, z.2.2 x = slots [] [] [] (encodeCount answer) x)
  short.1 == 0 && short.2.1.isSome && finish 0 && finish 7

def chargedDrain (trial : ℕ → Option Segment.Schedule) (ticks answer : ℕ) : Bool :=
  let finish (fuel : ℕ) := (trial fuel).any fun w =>
    w.last == ticks && w.word == encodeCount answer && w.cuts.isEmpty
  (trial (ticks-1)).isNone && finish ticks && finish (ticks+7)

/-- Detect precisely the instructions which empty the second factor.
Recording lengths only at these edges avoids rescanning a long word
at each transition. The timestamp is relative to interpolation entry. -/
structure WidthEvents where
  time : ℕ
  falls : List (ℕ × ℕ)

def widthEdges (start : ℕ) : Segment.PairedWatch WidthEvents := fun z pre post =>
  let now := z.time+1
  if decide (now > start) && !(pre.stk (slot .c)).isEmpty && (post.stk (slot .c)).isEmpty then
    ⟨now, (now, (post.stk (slot .d)).length) :: z.falls⟩
  else ⟨now, z.falls⟩

def unaryIs (bs : List Bool) (n : ℕ) : Bool := bs.length == n && bs.all id

def squareStore (I : Input) (rows : ℕ) (s : Store Bus) : Bool :=
  let n := I.n
  let x := 66283*(n+1)
  let old := Replay.store (Segment.callCells I (Segment.firstCut I))
  let good : Bus → Bool
    | .work (.reg .grid) => unaryIs (s (slot .grid)) (n+49)
    | .work (.reg .mask) => unaryIs (s (slot .mask)) (n+49)
    | .work (.reg .base) => unaryIs (s (slot .base)) 66283
    | .work (.reg .a) => unaryIs (s (slot .a)) (n+1)
    | .work (.reg .b) => unaryIs (s (slot .b)) (x-rows)
    | .work (.reg .c) => unaryIs (s (slot .c)) x
    | .work (.reg .d) => unaryIs (s (slot .d)) (x*rows)
    | .work (.reg .save) => unaryIs (s (slot .save)) rows
    | k => s k == old k
  decide (∀ k, good k = true)

/-- Stop at the first depletion of c, then resume at the empty
test. Inspect the complete store after two rows. Separately run
the adaptive controller to halt, without a budget or any pause. -/
def checkSingleSteps : IO Unit := do
  for n in List.range 6 do
    let I := antichainInput n
    let x := 66283*(n+1)
    let setup := Segment.squareAt n 0
    let first := setup+x+1
    let f := widthEdges setup
    let cut := Segment.scanEntry I f ⟨0, []⟩ first
    let mid := Replay.store cut.2.2
    unless cut.2.1.isSome && cut.1.1 == first && cut.1.2.falls == [(first,x)] &&
        mid (slot .c) == [] && unaryIs (mid (slot .tmp)) x && mid (slot .save) == unary 1 do
      throw <| IO.userError s!"first square depletion on {n} labels"
    let stop := Segment.squareAt n 2
    let r := Replay.scan pairedCode (Replay.meter f) (stop-first) cut.1 cut.2.1 cut.2.2
    let s := Replay.store r.2.2
    let [(j,y), (i,z)] := r.1.2.falls
      | throw <| IO.userError "expected two depletion events"
    unless r.2.1.isSome && r.1.1 == stop && r.1.2.time == stop &&
        i == first && j == first+2*x+3 && z == x && y == 2*x && squareStore I 2 s do
      throw <| IO.userError s!"resumed square on {n} labels"
    let a := Segment.walkAdaptive I (fun hits pre post =>
      if pre.l.isSome && post.l.isNone then hits+1 else hits) (0 : ℕ)
    unless a.1 == (Segment.antichainAdaptive n, 1) && a.2.1.isNone &&
        Replay.accepts (0, a.2) (encodeCount n.factorial) do
      throw <| IO.userError s!"single-pass adaptive halt on {n} labels"
    IO.println s!"Steps n {n} setup {setup} empty {i},{j} live {r.1.1} product {(s (slot .d)).length} adaptive {a.1.1} count {n.factorial}."

/-- The high zeros are never expanded at the original pair width.
Derive the low digits independently from the magnitude. -/
def paddedLow (W x : ℕ) : Packed.Tape :=
  let len := if x = 0 then 0 else x.log2 + 1
  Packed.plain (Stack.bits len x) ++ Packed.block false (W-len)

def tapeSize (xs : Packed.Tape) := (xs.map (fun p => p.2+1)).sum

def marksAre (xs : Packed.Tape) (n : ℕ) : Bool :=
  tapeSize xs == n && xs.all (fun p => p.1)

/-- The label changes only on the empty test. Compare the three
moving stacks by length and bit, every other stack including tab by
its entire list of blocks. -/
def checkCopyState (I : Input) (W j : ℕ)
    (r : Option (Label pairedBody.Lbl) × Packed.Memory Bus) : Bool :=
  let copy := pairedSite.right.right.left.left
  let back := j - (W+1)
  let ok (x : Bus) :=
    if x == lag .pw then marksAre (r.2 x) (W-j+back)
    else if x == lag .qw then marksAre (r.2 x) (min j W)
    else if x == lag .t1 then marksAre (r.2 x) (min j W - back)
    else r.2 x == Segment.packedRecords I x
  (if j ≤ W then copy.left.atTest r.1 else copy.right.atTest r.1) &&
    decide (∀ x, ok x = true)

/-- Four short windows in the original code after *all* samples.
The last two cross the failed pops of the two loops. -/
def checkRecordWindows : IO Unit := do
  -- The adaptive shortcut is small enough to exercise the actual
  -- log and selector, including a miss, without a supplied budget.
  let small := antichainInput 0
  let events := (Segment.walkAdaptive small Replay.recordEdge []).1.2.reverse
  unless events.length == 168 do
    throw <| IO.userError "adaptive log length"
  for j in [0, 83, 167, 168] do
    let selected := (Segment.walkAdaptive small Replay.selectEdge (j+1, none)).1.2.2
    match events[j]?, selected with
    | none, none => pure ()
    | some e, some f =>
      unless e.1.l.isSome && f.1.l.isSome && e.2.l.isNone == (j == 167) &&
          f.2.l.isNone == (j == 167) &&
          (decide (∀ k, e.1.stk k = f.1.stk k ∧ e.2.stk k = f.2.stk k)) do
        throw <| IO.userError "adaptive log selection"
    | _, _ => throw <| IO.userError "adaptive log bounds"
  for w in List.range 10 do
    for v in List.range 65 do
      unless Packed.expand (Packed.word w v) == enc w v do
        throw <| IO.userError "packed word truncation"
  for n in List.range 6 do
    let I := antichainInput n
    let W := Reader.pairWidth 0 n
    let G := n+49
    let start := Segment.recordBoundary n
    let mem := Segment.packedRecords I
    let table := mem (lag .tab)
    let expected := ((List.range G).map fun i =>
      let t := i+1
      let v := ((List.range (n+1)).map (fun j => t^j * (2*t+1)^(n-j))).sum
      paddedLow W t ++ paddedLow W v).flatten
    unless table == expected && tapeSize table == 2*G*W &&
        mem (lag .den) == paddedLow W 1 && marksAre (mem (lag .cnt)) G &&
        (n != 0 || Segment.antichainPaired n == Segment.pairedMinimum) do
      throw <| IO.userError s!"packed original sample table on {n} labels"
    for (i,len) in [(0,8), (W/2,8), (W-8,17)] do
      let mut r := Segment.recordWindow I i 0
      for k in List.range len do
        unless checkCopyState I W (i+k) r do
          throw <| IO.userError s!"bad packed state at {start+i+k}"
        let some l := r.1 | throw <| IO.userError "halt inside the width copy"
        r := Packed.issue (pairedCode l) r.2
      unless checkCopyState I W (i+len) r do
        throw <| IO.userError s!"bad packed endpoint at {start+i+len}"
    let r := Segment.recordWindow I (W-8) 17
    unless checkCopyState I W (W+9) r do
      throw <| IO.userError "bounded packed replay disagrees at restoration"
    -- Query the same states by absolute rank. Only unpack the small
    -- header and halt states. Check both sides of the last transition.
    let atRank := Segment.locate I
    let T := Segment.antichainPaired n
    let some first := Segment.cursorEdge (atRank 0)
      | throw <| IO.userError "missing paired header"
    let some last := Segment.cursorEdge (atRank (T-1))
      | throw <| IO.userError "missing paired halt transition"
    let [penultimate, final] := Segment.pairedSlice I (T-2) 2
      | throw <| IO.userError "short paired slice"
    unless penultimate.2.l.isSome && final.2.l.isNone &&
        (decide (∀ x, penultimate.2.stk x = final.1.stk x ∧ final.2.stk x = last.2.stk x)) &&
        (decide (∀ x, first.1.stk x = slots (encodeInput I) [] [] [] x)) &&
        atInterpolation pairedSite (atRank (Segment.entryDistance n)).1 &&
        marksAre ((atRank (Segment.drainBoundary n)).2 (lag .kn)) G &&
        last.1.l.isSome && last.2.l.isNone &&
        (decide (∀ x, last.2.stk x = slots [] [] [] (encodeCount n.factorial) x)) &&
        (Segment.cursorEdge (atRank T)).isNone &&
        (Segment.cursorEdge (atRank (T+7))).isNone do
      throw <| IO.userError s!"absolute paired endpoints on {n} labels"
    for j in [0, W/2, W-8, W, W+1, W+9, W+1+W/2, 2*W, 2*W+1] do
      unless checkCopyState I W j (atRank (start+j)) do
        throw <| IO.userError s!"absolute paired copy at {start+j}"
    -- Include the second failed pop and the first operation of the
    -- next flow, with the entire record table still on its stack.
    let j := 2*W+1-8
    let mut after := atRank (start+j)
    for k in List.range 9 do
      unless checkCopyState I W (j+k) after do
        throw <| IO.userError s!"bad restore state at {start+j+k}"
      let some l := after.1 | throw <| IO.userError "halt inside restore"
      after := Packed.issue (pairedCode l) after.2
    let consumer := pairedSite.right.right.left.right.left
    let some dropLabel := after.1 | throw <| IO.userError "halt after restore"
    unless (consumer.read dropLabel).isSome && marksAre (after.2 (lag .pw)) W &&
        marksAre (after.2 (lag .qw)) W && (after.2 (lag .t1)).isEmpty &&
        after.2 (lag .tab) == table do
      throw <| IO.userError "missing drop after width restoration"
    let issued := Packed.issue (pairedCode dropLabel) after.2
    let next := atRank (start+2*W+3)
    let fill := pairedSite.right.right.left.right.right.left
    unless (issued.1.bind fill.read).isSome && (next.1.bind fill.read).isSome &&
        marksAre (issued.2 (lag .pw)) W && marksAre (issued.2 (lag .qw)) (W-1) &&
        marksAre (next.2 (lag .pw)) W && marksAre (next.2 (lag .qw)) (W-1) &&
        (decide (∀ k, k ≠ lag .pw → k ≠ lag .qw → issued.2 k = next.2 k)) &&
        next.2 (lag .tab) == table do
      throw <| IO.userError "incorrect restored word width"
    let size (x : Lagrange.Reg) := tapeSize (r.2 (lag x))
    -- Each loop has W+1 tests. Sum its affine stack lengths from
    -- its first and last test, including the failed pop.
    let area (x : Lagrange.Reg) :=
      let len (offset : ℕ) := tapeSize ((atRank (start+offset)).2 (lag x))
      (W+1)*(len 0 + len W + len (W+1) + len (2*W+1))/2
    IO.println s!"Packed n {n} records {G} blocks {table.length} start {start} empty {start+W} restored {size .pw},{size .qw},{size .t1} areas {area .pw},{area .qw},{area .t1}."

/-- The counter test, both scans and each exit at three rows of
each multiplication. At n=0 the first multiplier has row width one. -/
def widthProbes (n t : ℕ) : List ℕ :=
  let m := 66283
  let x := m*(n+1)
  let rows (start h w : ℕ) :=
    let stride := 2*w+3
    let ranks := [0, h/2, h-1].flatMap fun i =>
      [0, 1, w, w+1, w+2, stride-1].map fun k => start + i*stride + k
    let last := start + h*stride
    ranks ++ [last, last+1, last+h+1]
  let u := 2*n+3
  let v := u + Layout.mulUCost m (n+1) + (2*x+2)
  let w := v + Layout.mulUCost x x
  ([0, 2*n+2, t/2, t-2, t-1] ++ rows u m (n+1) ++ rows v x x ++ rows w (x*x) x).eraseDups

def widthRegisters : List Bus :=
  ([.size, .base, .a, .b, .c, .d, .pw, .save, .tmp, .aux] : List SampleSweep.Reg).map wire.map

/-- Resume after the failed pop of base. Run the reader, transfer
the retained points and pop the largest point. The wide stack must
remain untouched up to the first instruction of zeroWord. -/
def checkMaskResume (I : Input) (prodEvent : Segment.Event) : IO ℕ := do
  let n := I.n
  let g := n+49
  let w := Reader.pairWidth 0 n
  let after := Segment.locate I (Segment.widthBoundary n + finishCost 66283 n)
  let some pc := after.1 | throw <| IO.userError "halted before mask"
  let initial : Replay.Restore.Frame Bus (Label pairedBody.Lbl) :=
    ⟨some pc, none, Packed.unpack after.2, []⟩
  let ts := Segment.allPoints n
  let ticks := Reader.readerTicks g ts + (2*ts.sum+4*g+1) + 1 + (g+1)
  let tick := Replay.Restore.accept pairedCode Segment.directEdge (fun (a : ℕ) _ _ => a+1)
  let some (observedSteps, state) :=
    Replay.Restore.consume tick [(ticks,prodEvent)] (some (0,initial))
    | throw <| IO.userError "early stop in mask transfer"
  let some fill := state.pc | throw <| IO.userError "missing first zero test"
  let mem := state.current.stk
  unless observedSteps == ticks && !(state.writes.any fun e => e.1 == slot .pw) &&
      marksAre (after.2 (slot .pw)) w && mem (slot .idx) == unary g &&
      mem (slot .point) == unary g && mem (slot .samples) == ulist ts.reverse.tail &&
      [slot .grid, slot .mask, slot .save, slot .source, slot .tmp, slot .aux].all
        (fun k => (mem k).isEmpty) do
    throw <| IO.userError "wrong first point"
  let v : Packed.Memory Bus := fun k =>
    if k == slot .pw then after.2 k else Packed.plain (mem k)
  let (some putBit, moved) := Packed.issue (pairedCode fill) v
    | throw <| IO.userError "halted at zero test"
  let (some _, written) := Packed.issue (pairedCode putBit) moved
    | throw <| IO.userError "halted at zero digit"
  unless marksAre (written (slot .pw)) (w-1) && marksAre (written (slot .base)) 1 &&
      written (slot .z) == [(false,0)] do
    throw <| IO.userError "wrong first digit"
  return observedSteps+2

/-- Start at the actual decoded state after the scale builder. Each
source is calculated independently. Issue the original instruction
and compare the destination against the next index on all stacks. -/
def checkWidthRoute (n readerSteps : ℕ) (stacks : Store Bus) : IO Unit := do
  let route := widthRoute 66283 n (fun k => stacks (wire.map k))
  let get (j : ℕ) := Segment.packWidth stacks (route.point j).2
  let probes := widthProbes n route.ticks
  let start := Segment.widthBoundary n
  let xs := Segment.Witness.WidthPackets.submission 66283 n
  let query := Segment.Witness.WidthPackets.readWord xs
  unless route.ticks == finishCost 66283 n &&
      xs.length == 12 && (query route.ticks).isNone &&
      (decide (∀ k, Packed.unpack (get 0) k = stacks k)) &&
      marksAre (route.finish .pw) (Reader.pairWidth 0 n) do
    throw <| IO.userError "width route endpoints"
  let mut totals := widthRegisters.map (fun _ => (0 : ℕ))
  let mut words : List ℕ := []
  for j in probes do
    let pc := Segment.widthLabel pairedSite (route.point j).1
    let src := get j
    let dst := Packed.issue (pairedCode pc) src
    let some z := query j | throw <| IO.userError "missing width packet word"
    unless z == Packed.actionWord (pairedCode pc) src do
      throw <| IO.userError s!"width packet mismatch at {start+j}"
    words := z :: words
    let next := if j+1 == route.ticks then Segment.packWidth stacks route.finish else get (j+1)
    let ok (k : Bus) :=
      if widthRegisters.contains k then marksAre (src k) (tapeSize (src k)) &&
        marksAre (dst.2 k) (tapeSize (next k)) && marksAre (next k) (tapeSize (next k))
      else src k == dst.2 k && dst.2 k == next k
    unless j < route.ticks && (dst.1.bind pairedSite.right.left.read).isSome &&
        (decide (∀ k, ok k = true)) do
      throw <| IO.userError s!"width transition at {start+j}"
    totals := List.zipWith (fun a k => a + tapeSize (src k) + 2*tapeSize (dst.2 k))
      totals widthRegisters
  let heights := String.intercalate "," (totals.map toString)
  IO.println s!"WidthRoute n {n} start {start} ticks {route.ticks} end {start+route.ticks} reader {readerSteps} probes {probes.length} heights {heights}."
  let bands := (xs.map fun x => x.2.runs.length).sum
  let codes := String.intercalate "," (words.reverse.map toString)
  IO.println s!"WidthSubmission n {n} packets {xs.length} bands {bands} ticks {route.ticks} probes {probes.length} words {codes}."

/-- Use the first saved edge as the sole seed. Decode across both
private phase boundaries up to finishWidth. Test the final saved
instruction and an out-of-range lookup without walking the middle. -/
def checkStream (I : Input) (bs : Replay.Projection.Blocks Segment.Event)
    (first grid total : ℕ) (a b : Segment.Event) : IO Unit := do
  let n := I.n
  let sample := bs.take first ++ [(grid,a), (n+60+333893,b)]
  let some (steps, state) := Segment.streamBlocks sample (fun i _ _ => i+1) (0 : ℕ)
    | throw <| IO.userError "restore before width"
  let some initial := Segment.restoreAt bs first
    | throw <| IO.userError "missing first grid instruction"
  let some final := Segment.restoreAt bs (total-1)
    | throw <| IO.userError "missing final instruction"
  let some log := Segment.restoreLog (bs.take first ++ [(16,a)])
    | throw <| IO.userError "short restore"
  let some hit := Segment.restoreAt bs (first+15)
    | throw <| IO.userError "missing restored private instruction"
  let some last := log.getLast? | throw <| IO.userError "empty restored log"
  let saved := state.current.stk
  unless steps == Segment.widthBoundary n && state.pc.isSome &&
      unaryIs (saved (slot .base)) 66283 && unaryIs (saved (slot .mask)) (n+49) &&
      unaryIs (saved (slot .grid)) (n+49) && atInterpolation pairedSite initial.1.l &&
      log.length == first+16 && final.2.l.isNone && (Segment.restoreAt bs total).isNone &&
      (decide (∀ k, hit.1.stk k = last.1.stk k ∧ hit.2.stk k = last.2.stk k ∧
        final.2.stk k = slots [] [] [] (encodeCount n.factorial) k)) do
    throw <| IO.userError s!"streaming restoration on {n} labels"
  let readerSteps ← checkMaskResume I b
  checkWidthRoute n readerSteps saved

/-- Check all stored blocks without expanding the three long ones. -/
def outsideBlock : ℕ × Segment.Event → Bool
  | (1, .direct e) => e.1.l.isSome
  | _ => false

def checkPhase (expected : Store Bus) (stage : Segment.Phase) : Segment.Event → Bool
  | .inside name src dst =>
    decide (name = stage) && decide (∀ k, src k = expected k ∧ dst k = expected k)
  | .direct _ => false

def checkProjection : IO Unit := do
  for n in List.range 6 do
    let I := antichainInput n
    let first := Segment.entryDistance n
    let bs := Segment.pairedBlocks I
    let (g,a) :: (p,b) :: (r,c) :: tail := bs.drop first
      | throw <| IO.userError "missing interpolation spans"
    let expected := Segment.caller (Replay.store (Segment.callCells I ⟨0,0,0⟩))
    let total := Replay.Projection.ticks bs
    let atTime := Replay.Projection.lookup bs
    unless (bs.take first).all outsideBlock && tail.all outsideBlock &&
        checkPhase expected .grid a && checkPhase expected .production b &&
        checkPhase expected .reconstruction c && g == Segment.entryGridTicks n &&
        first+g+p == Segment.recordBoundary n && total == Segment.antichainPaired n &&
        bs.length == Segment.zeroOutside n + 3 && (atTime total).isNone do
      throw <| IO.userError s!"paired projection on {n} labels"
    for (t,stage) in [(first, Segment.Phase.grid), (first+g, Segment.Phase.production),
        (first+g+p, Segment.Phase.reconstruction)] do
      let len := if stage = .grid then g else if stage = .production then p else r
      for j in [t, t+len/2, t+len-1] do
        unless (atTime j).any (checkPhase expected stage) do
          throw <| IO.userError s!"projected event at {j}"
    let some (.direct start) := atTime 0 | throw <| IO.userError "missing header edge"
    let some (.direct stop) := atTime (total-1) | throw <| IO.userError "missing halt edge"
    unless stop.2.l.isNone &&
        (decide (∀ k, start.1.stk k = slots (encodeInput I) [] [] [] k ∧
          stop.2.stk k = slots [] [] [] (encodeCount n.factorial) k)) do
      throw <| IO.userError "projected endpoints"
    checkStream I bs first g total a b
    let area (k : Bus) := Replay.Projection.total (Segment.portCost k (fun x _ => x.length)) bs
    IO.println s!"Projection n {n} first {first} grid {g} production {p} reconstruction {r} last {tail.length} blocks {bs.length} steps {total} count {value (stop.2.stk .output)} areas {area .source},{area (.work .acc)},{area .value},{area .output}."

/-- Run the actual prefix once per input. Read back its scale and mask,
then check every sample in record order against the independent log.
Repeat only the short continuation for the three boundary probes. -/
def checkEntries : IO Unit := do
  unless (Segment.observeEntry (chain 2)).isNone &&
      Segment.maskPoints [true, false, true, false] == [2,4] do
    throw <| IO.userError "entry replay guard or reversed mask"
  for n in List.range 6 do
    let I := antichainInput n
    let r := Segment.runEntry I
    let s := Replay.store r.scaledCells
    let ts := Segment.maskPoints (s (slot .mask))
    let grid := Segment.entryGridTicks n
    let scale := r.front - (grid + n + 60)
    let result := Segment.continueEntry pairedSite r.jump (r.jump.marks+1)
    unless r.live && r.first == Segment.entryDistance n &&
        r.budget - r.first == Segment.entryToHalt n && s (slot .base) == unary 66283 && s (slot .grid) == unary (n+49) &&
        ts == (List.range (n+49)).map (· + 1) && r.jump.marks == ts.length &&
        result.1 == 0 && result.2.1.isSome && hasCoefficient I ⟨0,0,0⟩ 1 result.2.2 &&
        r.budget == Segment.antichainPaired n && (r.trial (r.used-1)).isNone &&
        chargedDrain r.trial r.budget n.factorial do
      throw <| IO.userError s!"weighted entry replay on {n} labels"
    let values := String.intercalate "," ((Segment.twoRecords n ts).map toString)
    IO.println s!"Entry n {n} first {r.first} grid {grid} scale {scale} marks {r.jump.marks} last {r.last} count {n.factorial} local {r.budget-r.first} records {values} paired {r.budget}."

/-- Replay the entire last loop for each empty core and the last
4096 marks on the edge examples. No large unaccelerated prefix is run. -/
def checkDrains : IO Unit := do
  for n in List.range 6 do
    let I := antichainInput n
    let r := n+49
    let p := Segment.antichainPaired n
    let some w := Segment.discover pairedSite I 0 (Segment.zeroOutside n)
      | throw <| IO.userError "missing paired antichain visit"
    let [d] := w.cuts | throw <| IO.userError "wrong antichain visits"
    unless d.index == 0 && d.acc == 0 && d.steps+w.last == Segment.zeroOutside n &&
        (Segment.discover pairedSite I 0 (Segment.zeroOutside n-1)).isNone &&
        Segment.check pairedSite I (encodeCount n.factorial) 0 w.last [d] &&
        privateDrain I d (Segment.antichainInterpolation n) r 1 &&
        controllerDrain pairedSite I d r w.last n.factorial &&
        chargedDrain (Segment.pairedDrain I (Segment.zeroOutside n) p r) p n.factorial do
      throw <| IO.userError s!"antichain drain on {n} labels"
    IO.println s!"Drain h 0 n {n} entry {d.steps} marks {r} last {w.last} value 1 count {n.factorial} prefix {p-(r+1+w.last)}."
  let times := [Segment.edgePaired3, Segment.edgePaired4, Segment.edgePaired5, Segment.edgePaired6]
  for (m, p) in (List.range 4).zip times do
    let I := oneEdge m
    let w := (Segment.automatic I).result
    let [d] := w.cuts | throw <| IO.userError "wrong one-edge visits"
    let r := 4096
    let answer := I.n.factorial / 2
    let coefficient := I.n * (I.n-1) / 2
    let t := p - (d.steps+w.last)
    unless d.index == 1 && d.acc == 0 && d.steps+w.last == Segment.outsideTicks I &&
        privateDrain I d t 0 coefficient && privateDrain I d t r coefficient &&
        controllerDrain pairedSite I d r w.last answer &&
        controllerDrain adaptiveSite I d r w.last answer &&
        chargedDrain (Segment.drainLiteral pairedSite I p r) p answer &&
        chargedDrain (Segment.drainLiteral adaptiveSite I (p+11) r) (p+11) answer do
      throw <| IO.userError s!"one-edge drain on {I.n} labels"
    IO.println s!"Drain h 2 n {I.n} entry {d.steps} marks {r} last {w.last} value {coefficient} count {answer} prefix {p-(r+1+w.last)}."
  -- A full core can have previous visits and a nonzero incoming subtotal.
  for (I, answer) in [(chain 2, 1), (twoChains 2 2, 6)] do
    let price := Segment.outsideTicks I
    let some w := Segment.discover pairedSite I 0 price
      | throw <| IO.userError "missing paired full-core schedule"
    let some d := w.cuts.getLast? | throw <| IO.userError "missing full-core visit"
    unless (Exec.core I).length == I.n && w.cuts.length == answer && d.acc+1 == answer &&
        (Segment.discover pairedSite I 0 (price-1)).isNone &&
        Segment.check pairedSite I (encodeCount answer) 0 w.last w.cuts &&
        privateBoundary I d 1 1 && controllerDrain pairedSite I d 1 w.last answer do
      throw <| IO.userError s!"full-core drain on {I.n} labels"
    IO.println s!"FullDrain n {I.n} outside {price} visits {w.cuts.length} index {d.index} subtotal {d.acc} last {w.last} count {answer}."

/-- A supplied witness from the Python interpreter. Neither the
schedule finder nor the generator is used in this acceptance test. -/
def suppliedFront : List ℕ :=
  [6,5,5,5,5,9,9,5,39,8,39,8,5,39,39,5,5,5,5,
    5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,
    5,5,5,5,5,5,5,5,5,5,5,5,5,9,39,8,5,39,5,
    7,5,5,5,5,5]

def suppliedBack : List ℕ :=
  [168,5,33,5,33,5,39,8,39,8,5,39,39,5,6,9,39,8,39,
    8,5,39,39,5,33,6,5,5,5,6,6,5,39,8,39,8,5,39,
    39,5,5,7,6,5,6,6,5,33,33,5,33,33,5,39,33,5,33,
    39,5,164,158,5,33,39,5,39,33,5,33,39,5,6,5,5,5,5,
    9,5,7,5,5,5,5,7,7,5,5,5,39,33,5,6,39,5]

open Segment.Witness in
def checkSupplied : IO Unit := do
  let I := antichainInput 0
  let y := encodeCount 1
  let g := 758147
  let p := 1063773052897491358313679453478261
  let r := 53742248825462111908385802131601320
  let call := Item.visit 0 0 g p r
  let front := suppliedFront.map Item.one
  let back := suppliedBack.map Item.one
  let submit (item : Item) := front ++ item :: back
  let xs := submit call
  let ok := validate I y
  unless ok xs && ticks xs == Segment.pairedMinimum &&
      !ok xs.tail && !ok (xs ++ [.one 5]) && !ok xs.dropLast &&
      !ok (.one 7 :: xs.tail) && !ok (front ++ back) &&
      !ok (front ++ call :: .one 169 :: back.tail) &&
      !ok (submit (.visit 1 0 g p r)) && !ok (submit (.visit 0 4 g p r)) &&
      !ok (submit (.visit 0 0 (g+1) (p-1) r)) &&
      !ok (submit (.visit 0 0 g (p-1) (r+1))) &&
      !validate I (encodeCount 2) xs && !checkAll I y xs [suppliedFront, []] do
    throw <| IO.userError "supplied step witness or altered submission"
  -- Read the whole drain and suffix from successive packed cursors.
  let last := Segment.drainBoundary 0
  let chunks := [List.replicate 49 7, [], [5], suppliedBack.take 17, suppliedBack.drop 17, []]
  unless parts I (ticks xs) last chunks &&
      !parts I (ticks xs) last (chunks ++ [[5]]) &&
      !audit I y xs [(last, [6])] && !audit I y xs [(ticks xs + 1, [])] do
    throw <| IO.userError "split final drain and halt"
  IO.println "Checked the supplied 158 items, altered submissions and the split final drain."

open Segment.Witness in
def checkWitnesses : IO Unit := do
  checkSupplied
  for n in List.range 6 do
    let I := antichainInput n
    let xs := compact I
    let first := Segment.entryDistance n
    let .visit 0 0 g p r :: tail := xs.drop first
      | throw <| IO.userError "expected a single visit"
    let literal := fun x : Item => match x with
      | .one z => some z
      | .visit .. => none
    let left := (xs.take first).filterMap literal
    let right := tail.filterMap literal
    let w := Reader.pairWidth 0 n
    let start := Segment.recordBoundary n
    let tests : List Probe := [
      (first, [5,5,9,5,5,9,39,199,5,39,5,5,39,5,5]),
      (Segment.widthBoundary n + finishCost 66283 n - 9,
        List.replicate 8 7 ++ [5,39,7,8] ++ List.replicate 20 199),
      (start+w-8, List.replicate 8 199 ++ [5] ++ List.replicate 8 39),
      (start+2*w+1-8, List.replicate 8 39 ++ [5,7] ++ (List.replicate 32 [39,8]).flatten),
      (Segment.drainBoundary n, List.replicate (n+49) 7 ++ [5] ++ right.take 8)]
    unless left.length == first && right.length == tail.length &&
        first+g+p == start && start+r+tail.length == Segment.antichainPaired n &&
        audit I (encodeCount n.factorial) xs tests &&
        !window I (start+w-1) [199,39] && !window I (ticks xs) [5] do
      throw <| IO.userError s!"step witness on {n} labels"
    let words (zs : List ℕ) := String.intercalate "," (zs.map toString)
    let rows := tests.map fun x => s!"{x.1}={words x.2}"
    let windows := String.intercalate " " rows
    let runs := String.intercalate " " ((copyRuns w).map fun x => s!"{x.1}*{x.2}")
    IO.println s!"Witness n {n} before {words left} after {words right}."
    IO.println s!"ActionWindows n {n} {windows}."
    IO.println s!"CopyActions n {n} {runs}."

namespace AffineChecks
open Replay.Batch Routines Segment.Witness
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def pack (xs : Packed.Tape) : Tape :=
  xs.foldr (fun p t => push 0 ⟨(p.2 : ℤ)+1,0⟩ p.1 t) []

def signed (w : ℕ) (z : ℤ) : Tape :=
  if z < 0 then pack ((Packed.word w (-z-1).toNat).map fun p => (!p.1,p.2))
  else pack (Packed.word w z.toNat)

def wires (w : ℕ) (x y : ℤ) : File Alu :=
  [(.factor,(signed w x).reverse),(.operand,signed w y),(.acc,signed w 0)]

def tally (xs : List Tile) (z : ℕ) :=
  xs.foldl (fun acc t => t.runs.foldl (fun a b =>
    if b.2 == z then a + area b.1 (t.count-1) else a) acc) 0

def csv (xs : List ℕ) := String.intercalate "," (xs.map toString)

abbrev Op := Bool × Option Bool

def sequences {α : Type} (letters : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => letters.flatMap fun x => (sequences letters n).map (x :: ·)

def testCode : List Op → Option Bool → Code Bool Bool
  | [], none => .halt
  | [], some b => .jump b
  | (k,none) :: ops, _ => .take k (fun b => testCode ops b)
  | (k,some b) :: ops, last => .put k b (testCode ops last)

def testInputs (ops : List Op) (k : Bool) :=
  (List.range (ops.count (k,none) + 1)).flatMap (sequences [false,true])

/-- Try every read or write sequence through length four on two
stacks. Include all stack lengths up to the maximum number of reads
on that key, so a read can also see a prior write or an empty tape. -/
def checkFronts : IO Unit := do
  let letters : List Op := [false,true].flatMap fun k =>
    [(k,none),(k,some false),(k,some true)]
  let mut tests := 0
  let mut accepted := 0
  let mut rejected := 0
  let mut mutations := 0
  let mut paths : Std.HashMap (Replay.Batch.Path Bool) Unit := {}
  for size in List.range 5 do
    for ops in sequences letters size do
      let c := testCode ops none
      let prog : Program Bool Bool := fun _ => c
      for x in testInputs ops false do
        for y in testInputs ops true do
          let s : Store Bool := fun k => if k then y else x
          let ds := Replay.Actions.actions c s
          let f := Replay.Batch.front ds
          let r := frontStep prog false ds
          let v : File Bool := [(false,x.map (fun b => (b,Span.one))),(true,y.map (fun b => (b,Span.one)))]
          let shot := expose prog false v
          let some full := Turing.TM2.step (fun i => compile (prog i)) (cfg (some false) s)
            | throw <| IO.userError "missing compiled step"
          let ⟨_,smallValue,_⟩ := r
          let ⟨_,fullValue,_⟩ := full
          unless r.l == full.l && smallValue == fullValue && Replay.Actions.actions c f == ds &&
              shot.result.1 == full.l && shot.result.2.2 == ds do
            throw <| IO.userError "trimmed instruction changed branch"
          let some decoded := reissue prog false v shot.code
            | throw <| IO.userError "valid encoded path rejected"
          unless decoded.result == shot.result do
            throw <| IO.userError "word replay changed the compiled exit"
          for bad in [0,shot.code+1,5*shot.code,shot.code/5] do
            unless (reissue prog false v bad).isNone do
              throw <| IO.userError "accepted an altered action word"
            mutations := mutations+1
          for k in [false,true] do
            for b in [false,true] do
              let extended := Function.update f k (f k ++ [b])
              let file := [false,true].map fun j => (j,(extended j).map fun x => (x,Span.one))
              let extra := reissue prog false file shot.code
              let blocked := ds.contains (k,0)
              unless extra.isNone == blocked &&
                  (Replay.Actions.actions c extended == ds) == !blocked do
                throw <| IO.userError "failed read did not guard its own suffix"
              match extra with
              | none => rejected := rejected+1
              | some passed =>
                let dst := execute c extended
                unless passed.result.1 == dst.1 && passed.result.2.2 == ds &&
                    [false,true].all (fun j => memory passed.result.2.1 0 j == dst.2 j) do
                  throw <| IO.userError "incorrect suffix after a guarded step"
                accepted := accepted+1
            let tail := (s k).drop (f k).length
            let smaller := Function.update f k (f k).dropLast
            unless f k ++ tail == s k && r.stk k ++ tail == full.stk k &&
                memory shot.result.2.1 0 k == full.stk k &&
                ((f k).isEmpty || Replay.Actions.actions c smaller != ds) do
              throw <| IO.userError "incorrect stack frontier"
          paths := paths.insert ds ()
          tests := tests+1
  IO.println s!"StepFront {tests} paths {paths.size}."
  IO.println s!"StepGuard accepted {accepted} rejected {rejected} mutations {mutations}."

def checkIndex (ts : List Tile) (words : List ℕ) : IO Unit := do
  -- Include the first two requests past the end. A missing last
  -- instruction or an invented extra step would change the gaps.
  let seen := ts.foldl WordRuns.visit WordRuns.start
  unless seen == words.foldl WordRuns.one WordRuns.start do
    throw <| IO.userError "tile boundaries changed the single-step run count"
  let q := ts.foldl Queries.visit ⟨List.replicate (words.length+2) 0,[]⟩
  unless q.gaps == [0,0] && q.rev.reverse == words do
    throw <| IO.userError "dense tile queries disagree with literal issue"

def checkRows : IO Unit := do
  let sample : Tape := [(true,⟨0,1⟩),(false,⟨3,0⟩),(true,⟨-1,0⟩),(true,⟨4,0⟩)]
  for j in [:10] do
    unless bitsAt 0 (cutTape sample j) == (bitsAt 0 sample).drop j do
      throw <| IO.userError "wrong cut in a tape with empty blocks"
  -- Empty tiles, rows of unequal length, zero-length bands and
  -- a negative endpoint exercising the clipped-length fallback.
  let ts : List Tile := [⟨[],3⟩,⟨[(Span.one,11)],0⟩,
    ⟨[(⟨0,1⟩,7),(⟨-1,2⟩,8)],6⟩,⟨[(⟨4,-1⟩,9)],7⟩]
  checkIndex ts (ts.flatMap Tile.expand)
  -- Same endpoints, frequencies and length. Only the internal order differs.
  let a := [6,6,7,7,6].foldl WordRuns.one WordRuns.start
  let b := [6,7,6,7,6].foldl WordRuns.one WordRuns.start
  unless a.count == 3 && b.count == 5 do
    throw <| IO.userError "equal word totals obscured a change of order"
  -- The failed read goes to halt. Empty rows and clipped zero counts
  -- must contribute no instruction, including after that halt.
  let machine : Program Bool Bool := fun _ => .take false (fun _ => .halt)
  let init := some (Replay.Batch.State.mk (some false) ([] : File Bool) Tally.start)
  let tile : Tile := ⟨[(⟨-1,1⟩,5)],3⟩
  let endRun := ReaderState.visit machine init tile
  unless endRun.any (fun u => u.pc.isNone && u.acc.steps == 1) &&
      (ReaderState.visit machine endRun tile).isNone &&
      (ReaderState.visit machine init ⟨[(Span.one,6)],1⟩).isNone do
    throw <| IO.userError "accepted a wrong word or an instruction past halt"
  let flat : Packet := (.flat,⟨[(Span.one,5)],1⟩)
  let takeOne := acceptPacket machine (.known Bool)
  let accepted := takeOne init flat
  unless accepted.any (fun u => u.pc.isNone && u.acc.steps == 1) &&
      (takeOne accepted flat).isNone &&
      (takeOne init (.flat,⟨[(Span.one,6)],1⟩)).isNone &&
      (takeOne init (.flat,⟨[(⟨2,0⟩,5)],1⟩)).isNone &&
      (takeOne init (.cycle 4,⟨[(Span.one,5)],2⟩)).isNone &&
      (takeOne init (.flat,tile)).isNone do
    throw <| IO.userError "invalid guided exit or repetition"
  let n := Reader.pairWidth 0 0
  let huge : Tile := ⟨[(Span.one,6),(⟨1,1⟩,7),(⟨n,-1⟩,6)],n⟩
  let across := (WordRuns.start.one 6).visit huge
  unless across.first == some 6 && across.last == some 6 && across.count == 2*n+1 do
    throw <| IO.userError "lost an equal join between rows"
  unless huge.countBetween 7 0 huge.ticks == n*(n+1)/2 &&
      huge.countBetween 7 ((n-1)*(n+2)+1) (huge.ticks-1) == n do
    throw <| IO.userError "wrong rank in a growing band"
  for t in ts do
    let xs := t.expand
    for j in List.range (xs.length+2) do
      for i in List.range (j+1) do
        for z in [6,7,8,9,11] do
          unless t.countBetween z i j == (((xs.drop i).take (j-i)).filter (· == z)).length do
            throw <| IO.userError s!"wrong frequency of {z} between {i} and {j}"
      unless t.wordAt j == xs[j]? do
        throw <| IO.userError s!"wrong tile index at {j}"

/-- Issue the very same proposed tiles to another register file.
Dropping the tags must recover the complete original grouping. -/
def guidedArithmetic {L : Type} [DecidableEq L] (P : Program Alu L)
    (start finish : L) (v : File Alu) (ts : List Tile) :
    IO (Replay.Batch.State Alu L Tally × List (TileView Alu L)) := do
  let mut src := (some start,v)
  let mut dst := some (Replay.Batch.State.mk (some start) v Tally.start)
  let mut views : List (TileView Alu L) := []
  for t in ts do
    let some l := src.1 | throw <| IO.userError "early arithmetic halt"
    let (g,r) := offer P (.known L) 128 l src.2
    unless r.2.2.count == t.count && r.2.2.runs == t.runs do
      throw <| IO.userError "guide changed the grouping"
    let x := viewTile P (.known L) l src.2 t g
    unless x.tile.count == t.count && x.tile.runs == t.runs do
      throw <| IO.userError "view changed a band or a repetition count"
    views := x :: views
    dst := acceptPacket P (.known L) dst (g,t)
    src := (r.1,r.2.1)
  let some u := dst | throw <| IO.userError "guided arithmetic rejected"
  unless src.1 == some finish && u.pc == src.1 && u.stacks == src.2 do
    throw <| IO.userError "guided arithmetic changed the exit"
  return (u,views.reverse)

/-- In small runs compare every indexed transition with a continuous
literal execution. In wide runs use independent seeks for the probes. -/
def checkViews {L : Type} [DecidableEq L] (P : Program Alu L)
    (start finish : L) (v : File Alu) (views : List (TileView Alu L))
    (w stride steps : ℕ) : IO ℕ := do
  let matchShot (hit : Option (Shot Alu L)) (l : L) (s : File Alu) : IO (Option L × File Alu) := do
    let some x := hit | throw <| IO.userError "missing arithmetic configuration"
    let y := expose P l s
    unless x.label == l && x.source == s && x.result == y.result do
      throw <| IO.userError "indexed and literal arithmetic configurations differ"
    pure (y.result.1,y.result.2.1)
  unless (findShot P views steps).isNone do
    throw <| IO.userError "arithmetic view overran the failed dispatch"
  if w ≤ 128 then
    let mut src := (some start,v)
    let mut time := 0
    for x in views do
      for j in [:x.tile.ticks] do
        let some l := src.1 | throw <| IO.userError "literal arithmetic ended early"
        src ← matchShot (x.lookup P j) l src.2
        time := time+1
    unless time == steps && src.1 == some finish do
      throw <| IO.userError "missing arithmetic exit"
    return time+1
  let probes := [0,1,w/2,w,w+1,stride-1,stride,(w/2)*stride+w/2,steps-2,steps-1]
  for j in probes do
    let s := travel P (.known L) 128 j ⟨some start,v,Tally.start⟩
    let some l := s.pc | throw <| IO.userError "missing wide arithmetic label"
    unless s.acc.steps == j do
      throw <| IO.userError "short arithmetic seek"
    let _ ← matchShot (findShot P views j) l s.stacks
  return probes.length+1

/-- Query late, interior, first and absent occurrences. Repeating
the first request checks that the search preserves request order. -/
def surveyRequests (w : ℕ) (sizes : List ℕ) : List (ℕ × ℕ) :=
  (sizes.zipIdx.flatMap fun p =>
    [p.1-1,p.1/2+w/3,0,p.1,0].map fun j => (p.2+1,j)) ++ [(5,0)]

/-- Positions on this one line are shifted by one so zero denotes a miss. -/
def surveyReport (s : Survey) (steps w : ℕ) (sizes : List ℕ) : IO String := do
  let counts := (List.range 6).map s.1.hits
  let qs := surveyRequests w sizes
  unless s.1.steps == steps && counts.sum == steps && s.1.hits 5 == 0 &&
      sizes.zipIdx.all (fun p => s.1.hits (p.2+1) == p.1) &&
      s.1.runs.first == some 0 && s.1.runs.last == some 0 &&
      s.1.runs.count == 1+2*(sizes.sum/w) && qs.length == s.2.length do
    throw <| IO.userError "incorrect addressed transfer survey"
  let mut positions : List ℕ := []
  for ((z,j),(key,h)) in qs.zip s.2 do
    unless key == z && h.result.isSome == decide (j < s.1.hits z) do
      throw <| IO.userError "incorrect transfer rank cutoff"
    match h.result with
    | none => positions := 0 :: positions
    | some (i,v) =>
      unless v == z && decide (i < steps) do
        throw <| IO.userError "wrong selected transfer or clock"
      positions := (i+1) :: positions
  return s!"steps {steps} runs {s.1.runs.count} counts {csv counts} picks {csv positions.reverse}."

def arithmeticSurvey {L : Type} [DecidableEq L] (P : Program Alu L)
    (views : List (TileView Alu L)) (div : Bool) (w steps : ℕ) : IO String := do
  let f : PathTag Alu L := fun _ => columnTag (K := Alu) .operand .acc .saved .result 1
  let ts := views.map fun x => x.recode P f
  let n := if div then 2*w*w else w*w
  let sizes := [n,n]
  let qs := surveyRequests w sizes
  let plan : TagPattern.Script := [(w,TagPattern.columnLine w 1 div),(1,[(1,0)])]
  let (s,rest) := ts.foldl TagPattern.check (surveyStart qs,some plan)
  let bad := [(w,(TagPattern.columnLine w 1 div).reverse),(1,[(1,0)])]
  unless rest == some [] && (ts.foldl TagPattern.visit (some bad)).isNone do
    throw <| IO.userError "arithmetic order or reversed-row rejection failed"
  for ((z,j),(_,h)) in qs.zip s.2 do
    unless h.result == selectEvent z ts 0 j do
      throw <| IO.userError "retained and streaming selection disagree"
    if let some (i,v) := h.result then
      let some x := findShot P views i | throw <| IO.userError "missing selected column"
      unless f x.label x.result.2.2 == v do
        throw <| IO.userError "selected column has the wrong address sequence"
  if w ≤ 128 then
    let mut tags : List ℕ := []
    for x in views do
      for i in [:x.tile.ticks] do
        let some y := x.lookup P i | throw <| IO.userError "missing column tag"
        tags := f y.label y.result.2.2 :: tags
    unless tags.reverse == ts.flatMap Tile.expand do
      throw <| IO.userError "tag sequence disagrees with the indexed configurations"
  surveyReport s steps w sizes

def arithmetic {L : Type} [DecidableEq L] (P : Program Alu L) (start finish : L)
    (div : Bool) (w : ℕ) (x y : ℤ) : IO Unit := do
  let s := wires w x y
  let keep (xs : List Tile) (t : Tile) := t :: xs
  let stop := fun i (_ : File Alu) => decide (i = finish)
  let run := walk P (.known L) 128 keep stop 20000 ⟨some start,s,[]⟩
  let target := if div then 0 else x*y
  let answer := if div then signed w 1 else []
  let steps := run.acc.foldl charge 0
  unless run.pc == some finish && read .factor run.stacks == [] &&
      read .operand run.stacks == signed w y && read .acc run.stacks == signed w target &&
      read .saved run.stacks == [] && read .result run.stacks == [] &&
      read Routines.quo run.stacks == answer && read Routines.lhs run.stacks == [] &&
      steps == (if div then HasseCounting.Stack.Div.ticks w w else Mul.ticks w w) do
    throw <| IO.userError s!"affine arithmetic on {x}, {y} at {w} bits"
  -- Cut the middle row inside its first scan, cross the failed read,
  -- then resume the compressed pass on the actual resulting stacks.
  let offset := (w/2)*(if div then 4*w+5 else 2*w+3) + w - 7
  let middle := focusRange P (.known L) 128 offset 19 (fun xs x => x.code :: xs)
    ⟨some start,s,Tally.start⟩ ([] : List ℕ)
  let selected := middle.2.reverse
  let gaps := offset :: (List.replicate 18 0 ++ [steps-offset-19])
  let indexed := run.acc.reverse.foldl Queries.visit ⟨gaps,[]⟩
  let resumed := travel P (.known L) 128 (steps-offset-19) middle.1
  unless middle.1.acc.steps == offset+19 && selected.length == 19 &&
      indexed.rev.reverse == selected && indexed.gaps == [0] &&
      resumed.pc == some finish && resumed.stacks == run.stacks && resumed.acc.steps == steps &&
      resumed.acc.bins.toList.all (fun p => tally run.acc p.1 == p.2) do
    throw <| IO.userError s!"arithmetic window at {offset}"
  let (checked,views) ← guidedArithmetic P start finish s run.acc.reverse
  let survey ← arithmeticSurvey P views div w steps
  let probes ← checkViews P start finish s views w (if div then 4*w+5 else 2*w+3) steps
  unless checked.acc.steps == steps && checked.acc.runs == resumed.acc.runs &&
      checked.stacks == run.stacks &&
      checked.acc.bins.toList.all (fun b => resumed.acc.hits b.1 == b.2) do
    throw <| IO.userError "guided arithmetic and resumed run disagree"
  if w ≤ 128 then
    let one := walk P .skip 0 keep stop (steps+1) ⟨some start,s,[]⟩
    let xs := (enc w x).reverse
    let ys := enc w y
    let zero := List.replicate w false
    let words := if div then Replay.Columns.divWords xs ys zero else Replay.Columns.mulWords xs ys zero
    checkIndex run.acc.reverse words
    let some (watched,zs) := watchSupply P (fun zs x => x.code :: zs) words
        ⟨some start,s,Tally.start⟩ ([] : List ℕ)
      | throw <| IO.userError "word observer rejected the arithmetic stream"
    unless zs.reverse == words && watched.pc == checked.pc && watched.stacks == checked.stacks do
      throw <| IO.userError "word observer and guided reader disagree"
    let source := some (Replay.Batch.State.mk (some start) s Tally.start)
    let some replayed := run.acc.reverse.foldl (ReaderState.visit P) source
      | throw <| IO.userError "guarded single-step replay failed"
    unless replayed.pc == some finish && replayed.stacks == run.stacks &&
        replayed.acc.steps == steps && replayed.acc.runs == resumed.acc.runs &&
        replayed.acc.bins.toList.all (fun p => tally run.acc p.1 == p.2) do
      throw <| IO.userError "word replay and grouped arithmetic disagree"
    unless one.pc == some finish && one.stacks == run.stacks &&
        selected == (words.drop offset).take 19 &&
        resumed.acc.runs == words.foldl WordRuns.one WordRuns.start &&
        one.acc.reverse.flatMap Tile.expand == words &&
        run.acc.reverse.flatMap Tile.expand == words do
      throw <| IO.userError "column, compressed and single-step traces differ"
    -- Every nonempty row contains word 5 strictly after dispatch.
    -- Resume at a cut inside a scan and recover all failed tests.
    let watch := fun (z : ℕ) => z == 5 || z == 28 || z == 29
    let expected := words.foldl (fun (a : ℕ × Events) z =>
      (a.1+1, if watch z then (a.1,z) :: a.2 else a.2)) (0,[])
    let cut := monitor P (.known L) 128 watch offset ⟨some start,s,Tally.start⟩ []
    let found := poll P (.known L) 128 watch stop (steps+1) cut.1 cut.2
    unless cut.1.acc.steps == offset && found.1.pc == some finish &&
        found.1.stacks == one.stacks && found.1.acc.steps == expected.1 &&
        found.2 == expected.2 do
      throw <| IO.userError "lost an event inside an arithmetic row"
  else
    let zs := ((run.acc.flatMap (fun t => t.runs.map Prod.snd)).eraseDups).mergeSort (fun a b => decide (a ≤ b))
    let counts := zs.map (fun z => s!"{z}*{tally run.acc z}")
    let words := String.intercalate " " counts
    let name := if div then "div" else "mul"
    IO.println s!"ColumnSurvey {name} {x} {y} {survey}"
    IO.println s!"ColumnOrder {name} {x} {y} steps {steps}."
    IO.println s!"BandStates {name} {x} {y} steps {steps} probes {probes}."
    IO.println s!"Guided {name} {x} {y} steps {checked.acc.steps}."
    IO.println s!"Affine {name} {x} {y} steps {steps} words {words}."
    IO.println s!"AffineFocus {name} {x} {y} at {offset} words {csv selected}."

open Replay.Columns in
def checkMasks (w : ℕ) : IO Unit := do
  let y := enc w (-179)
  let z := enc w 311
  let r := addRow true y z
  for (ys,zs,rs) in [(y,z,r),(y.reverse,r.reverse,r.reverse)] do
    let words := forward ys zs rs
    for b in [false,true] do
      for d in [false,true] do
        for v in [false,true] do
          unless maskCount b d v ys zs rs == (words.filter (· == cell b d v)).length do
            throw <| IO.userError s!"column mask at width {w}"

def reportActions (terms : ℕ) (h : Tally) : IO Unit := do
  let rows := h.bins.toList.mergeSort (fun a b => decide (a.1 ≤ b.1))
  unless rows.all (fun p => decide (0 < p.2)) && (rows.map Prod.snd).sum == h.steps do
    throw <| IO.userError "action frequencies do not sum to the observed duration"
  if terms == 49 then
    let balance := fun b => (rows.map fun p => (p.2 : ℤ) * Replay.Actions.net b p.1).sum
    unless balance false == -1 && balance true == 1 do
      throw <| IO.userError "paired halt changed the wrong bit populations"
  let words := String.intercalate " " (rows.map fun p => s!"{p.1}*{p.2}")
  IO.println s!"PairedActions n 0 terms {terms} steps {h.steps} words {words}."
  let some a := h.runs.first | throw <| IO.userError "missing initial action"
  let some b := h.runs.last | throw <| IO.userError "missing final action"
  unless decide (0 < h.runs.count ∧ h.runs.count ≤ h.steps) do
    throw <| IO.userError "invalid number of action runs"
  IO.println s!"PairedRuns n 0 terms {terms} steps {h.steps} runs {h.runs.count} first {a} last {b}."

def atRecords (l : Label pairedBody.Lbl) (_ : File Bus) : Bool :=
  pairedSite.right.right.left.left.left.atTest (some l)

/-- The eleven action words with positive frequencies below 100,000
in the prior full Python tally. Test the set independently at halt. -/
def selectedWords : List ℕ := [9,29,128,129,164,188,189,698,699,899,4749]

def selected (z : ℕ) : Bool := selectedWords.contains z

abbrev Observed (I : Input) := Recorder I selected

/-- Retain every position exactly. Within a line only the first
position is absolute. Later pairs give a positive distance and word. -/
def reportEvents (h : Tally) (xs : Events) (old : ℕ) : IO Unit := do
  for z in selectedWords do
    unless (xs.filter fun e => e.2 == z).length == h.hits z do
      throw <| IO.userError s!"missing event for word {z} at {h.steps}"
  let mut i := 0
  let mut prev := 0
  let mut q := 0
  let mut line : List String := []
  for (pos,z) in xs do
    unless selected z && decide (pos < h.steps) && (i == 0 || decide (prev < pos)) do
      throw <| IO.userError s!"invalid event {i} at {pos}"
    if z == 29 then
      q := q+1
      if old ≤ i then
        IO.println s!"PairedSelect 29 hit {q} at {pos}."
    if old ≤ i then
      let delta := if line.isEmpty then pos else pos-prev
      line := s!"{delta}/{z}" :: line
      if line.length == 64 then
        let words := String.intercalate "," line.reverse
        IO.println s!"PairedEvents {i+1-64} {words}."
        line := []
    i := i+1
    prev := pos
  unless line.isEmpty do
    let words := String.intercalate "," line.reverse
    IO.println s!"PairedEvents {i-line.length} {words}."

def runString (xs : List ℕ) : String :=
  let runs := xs.foldl (fun (acc : List (ℕ × ℕ)) z =>
    match acc with
    | (v,n) :: rest => if z == v then (v,n+1) :: rest else (z,1) :: acc
    | [] => [(z,1)]) []
  String.intercalate "," (runs.reverse.map fun (z,n) => s!"{z}*{n}")

def reportLiteral (offset : ℕ) (xs : List ℕ) : IO Unit := do
  IO.println s!"PairedLiteral {offset} {runString xs}."

abbrev Windows := IO.Ref Issued.Ranges

/-- Record only actions actually issued. A repeated strip moves
the clock but contributes no interval to the individual total. -/
def issuedStrips (windows : Windows) (start : ℕ) (parts : List Strip) : IO Unit := do
  let mut pos := start
  for part in parts do
    match part with
    | .issued xs =>
      let stop := pos+xs.length
      windows.modify fun ws => (pos,stop) :: ws
      pos := stop
    | .repeated n _ => pos := pos+n

/-- Use the original twelve guides and independently regenerate a strict
index from the same live file. Never call the per-word comparison on
the whole width. Inspect the ends of cuts inside the copy and drains. -/
def strictWidth (n : ℕ) : IO Unit := do
  let I := antichainInput n
  let start := Segment.widthBoundary n
  let p := Tandem.reach I 256 128 start
  let xs := WidthPackets.submission 66283 n
  let len := finishCost 66283 n
  let s := p.lead.state
  let accept := acceptPacket pairedCode Segment.pairedMatch
  let some v := xs.foldl accept (some s)
    | throw <| IO.userError s!"original guides rejected on {n} labels"
  let pre := strictSlice pairedCode Segment.pairedMatch 256 start (origin I)
  let some entry := pre.foldl accept (some (origin I))
    | throw <| IO.userError "strict header prefix rejected"
  let some label := entry.pc | throw <| IO.userError "halt at width entry"
  let some (exitState,original) := indexPackets pairedCode Segment.pairedMatch (origin I)
      (pre ++ xs)
    | throw <| IO.userError "header and unchanged guides rejected"
  let fromHeader := findShot pairedCode original
  unless entry.acc.steps == start && decide (entry.stacks = s.stacks) &&
      Segment.pairedMatch.same label WidthPackets.builder.start &&
      exitState.acc.steps == v.acc.steps && decide (exitState.stacks = v.stacks) &&
      (fromHeader (start+len)).isNone do
    throw <| IO.userError "strict file or endpoint differs from direct seek"
  let ys := p.repack 128 xs
  let some (u,vs) := indexPackets pairedCode Segment.pairedMatch s ys
    | throw <| IO.userError "strict width index rejected"
  let get := findShot pairedCode vs
  unless p.time == start && v.pc.isSome && u.pc.isSome && v.acc.steps == start+len &&
      u.acc.steps == v.acc.steps && u.acc.runs == v.acc.runs &&
      v.acc.bins.toList.all (fun b => u.acc.hits b.1 == b.2) &&
      u.acc.bins.toList.all (fun b => v.acc.hits b.1 == b.2) &&
      decide (∀ k, read k u.stacks = read k v.stacks) && (get len).isNone &&
      tapeHeight (read (slot .pw) u.stacks) == Reader.pairWidth 0 n do
    throw <| IO.userError "regenerated width disagrees with the submission"
  let cuts := [1,2*n+2,2*n+3,len/2,len-1,len]
  let mut words : List ℕ := []
  for stop in cuts do
    let zs := strictSlice pairedCode Segment.pairedMatch 256 stop s
    let some (w,views) := indexPackets pairedCode Segment.pairedMatch s zs
      | throw <| IO.userError "strict cut rejected"
    let some x := findShot pairedCode views (stop-1)
      | throw <| IO.userError "missing last step before cut"
    let some y := get (stop-1) | throw <| IO.userError "missing full-width step"
    let some t := fromHeader (start+stop-1) | throw <| IO.userError "missing header-relative step"
    unless t.code == x.code && Segment.pairedMatch.same t.label x.label &&
        decide (∀ k, read k t.source = read k x.source ∧ read k t.result.2.1 = read k x.result.2.1) &&
        w.acc.steps == start+stop && (findShot pairedCode views stop).isNone &&
        x.code == y.code && WidthPackets.readWord xs (stop-1) == some x.code &&
        Segment.pairedMatch.same x.label y.label &&
        decide (∀ k, read k x.source = read k y.source ∧
          read k x.result.2.1 = read k y.result.2.1 ∧ read k w.stacks = read k x.result.2.1) do
      throw <| IO.userError "strict prefix differs from width index"
    words := x.code :: words
  IO.println s!"StrictWidth n {n} start {start} stop {u.acc.steps} cuts {csv cuts} words {csv words.reverse}."

/-- A fault in a gap must be caught by the complementary pass. A
fault in the initial union must fail even before checking the gaps. -/
def streamIntervals : IO Unit := do
  let I := antichainInput 0
  let xs := strictSlice pairedCode Segment.pairedMatch 128 32 (origin I)
  let get := lookupPackets pairedCode Segment.pairedMatch (origin I) xs
  let want := fun i => ((get i).map Shot.code).getD 0
  let bad := fun (j i : ℕ) => if i == j then want i + 1 else want i
  let rs : Issued.Ranges := [(17,32),(31,32),(1,4),(3,10),(7,7)]
  let credit := Tandem.credited I 128 256 32
  let both := Tandem.completeRanges I 256 128 32
  unless Tandem.durationOf xs == 32 && (get 32).isNone &&
      credit want rs == some 24 && both want rs == some 24 &&
      credit (bad 16) rs == some 24 && (both (bad 16) rs).isNone &&
      (credit (bad 31) rs).isNone && (both (bad 31) rs).isNone &&
      both want [] == some 0 && both want [(0,32)] == some 32 &&
      (both want ((32,33) :: rs)).isNone && (both want ((9,8) :: rs)).isNone do
    throw <| IO.userError "incorrect distinct coverage or gap comparison"
  let o := StepObserver.words (fun (codes : List ℕ) z => z :: codes)
  let expected := (List.range 32).reverse.map want
  let keys := (0 :: expected).eraseDups
  for spans in [rs,[],[(0,32)],[(1,32)],[(0,31)]] do
    let holes := Issued.gaps 32 spans
    let (u,rows) := GapFrequency.survey I keys 256 32 holes
    let (v,blocks) := Reissue.replay I 128 32 holes
    unless rows == GapFrequency.tabulate keys blocks && u.state.acc.steps == 32 &&
        u.state.acc.runs == v.state.acc.runs && u.state.stacks == v.state.stacks do
      throw <| IO.userError "gap frequencies differ from literal reissue"
    let (endPoint,changes) := GapRuns.survey I 128 32 holes
    unless changes == GapRuns.tabulate blocks && endPoint.state.acc.steps == 32 &&
        endPoint.state.acc.runs == v.state.acc.runs && endPoint.state.stacks == v.state.stacks do
      throw <| IO.userError "gap runs differ from literal reissue"
  let mixed := fun (lookup : PacketObserver.Index) windows =>
    PacketObserver.observe I 128 256 32 lookup o windows []
  let hole := fun (j i : ℕ) => if i == j then none else get i
  unless mixed get rs == some (24,expected) && mixed (hole 16) rs == some (24,expected) &&
      (mixed (hole 31) rs).isNone && (mixed get ((32,33) :: rs)).isNone &&
      mixed get [] == some (0,expected) && mixed get [(0,32)] == some (32,expected) do
    throw <| IO.userError "indexed and direct instructions were observed out of order"

/-- Cross the last square row, the entire restoration, then two cube
rows. Only the test data use the row shape. Both cursors start at
the header and determine their own branches on their own stacks. -/
def tandemWidth (I : Input) : IO Unit := do
  let m := 66283
  let last := Segment.squareTicks m 0 (m-1)
  let pos := Segment.widthBoundary 0 + last
  let p := Tandem.reach I 256 128 pos
  let wide : Span := ⟨m,0⟩
  let row : Replay.Batch.Row := [(Span.one,39),(wide,199),(Span.one,5),(wide,39),(Span.one,5)]
  let stride := 2*m+3
  let test := pos+stride
  let cube := test+m+2
  let restore : Tile := ⟨[(Span.one,5),(wide,39),(Span.one,5)],1⟩
  let some q := Tandem.consume 128 (some p) ⟨row,1⟩
    | throw <| IO.userError "final square row rejected"
  let some u := Tandem.consume 256 (some q) restore
    | throw <| IO.userError "square restoration rejected"
  let some v := Tandem.consume 128 (some u) ⟨row,2⟩
    | throw <| IO.userError "first cube rows rejected"
  let wrong : Tile := ⟨[(Span.one,5),(wide,39),(Span.one,7)],1⟩
  let bad := q.checkBlock 256 (m+2) (Tandem.expected wrong test)
  let rejected := [wrong,restore].foldl (Tandem.consume 128) (some q)
  let indexed := Tandem.checkWidth I 256 128 (last+stride-3) 7
  unless p.time == pos && q.time == test && u.time == cube && v.time == cube+2*stride &&
      indexed.2 == (test+4,true) && bad.2 == (cube-1,false) && rejected.isNone &&
      bad.1.time == cube do
    throw <| IO.userError "wrong square handoff or mismatch position"
  for pair in [q,u,v] do
    let l := pair.lead.state
    let r := pair.follow.state
    let some pc := l.pc | throw <| IO.userError "premature halt in unary product"
    unless r.pc.any (Segment.pairedMatch.same pc) && l.acc.steps == r.acc.steps &&
        l.acc.runs == r.acc.runs && decide (∀ k, read k l.stacks = read k r.stacks) do
      throw <| IO.userError s!"cursors failed to rejoin at {pair.time}"
  let heights := widthRegisters.map (fun k => tapeHeight (read k v.lead.state.stacks))
  unless heights == [0,m,1,m,m,m*m-2,2*m,2,0,0] do
    throw <| IO.userError "bad cube registers"
  IO.println s!"PairedTandem width {p.time} test {q.time} cube {u.time} stop {v.time} mismatch {bad.2.1}."

/-- Two independent passes from the delimiter. One issues the header,
width setup and even square rows. The other issues the odd rows.
Both must reach the next dispatch with identical tapes and counters. -/
def squarePartition (I : Input) : IO (ℕ × Issued.Ranges) := do
  let start := Segment.widthBoundary 0
  let m := 66283
  let setup := widthSetupTicks m 0
  let rows := 128
  let stride := 2*m+3
  let stop := start+Segment.squareTicks m 0 rows
  let odd := Reissue.alternate (start+setup) stride (rows/2)
  let (a,evenBlocks) := Reissue.ledger I 256 stop odd
  let (b,oddBlocks) := Reissue.replay I 128 stop odd
  let some l := a.state.pc | throw <| IO.userError "halt before square dispatch"
  let u := a.state
  let v := b.state
  let heights := [0,m,1,m-rows,m,m*rows,0,rows,0,0]
  unless v.pc.any (Segment.pairedMatch.same l) && u.acc.steps == stop &&
      v.acc.steps == stop && u.acc.runs == v.acc.runs &&
      decide (∀ k, read k u.stacks = read k v.stacks) &&
      widthRegisters.map (fun k => tapeHeight (read k u.stacks)) == heights do
    throw <| IO.userError "complementary square runs failed to rejoin"
  let move := List.replicate m 39 ++ [5]
  let copy := List.replicate m 199 ++ [5] ++ move
  let first := [5,5,9] ++ (List.replicate m [39,199,5,39,5]).flatten ++ [5] ++ move ++ copy
  let row := 39 :: copy
  let (0,initial) :: rest := evenBlocks | throw <| IO.userError "missing header"
  unless first.length == setup && row.length == stride && initial.drop start == first ++ row &&
      rest.all (fun r => r.2 == row) && oddBlocks.all (fun r => r.2 == row) &&
      Reissue.spans oddBlocks == odd && Reissue.spans evenBlocks == Issued.between stop odd do
    throw <| IO.userError "incomplete square observations"
  let spans := Reissue.spans evenBlocks ++ Reissue.spans oddBlocks
  unless Issued.count stop spans == some stop && (Issued.gaps stop spans).isEmpty do
    throw <| IO.userError "missing position in square prefix"
  IO.println s!"PairedSquare start {start} setup {setup} rows {rows} stride {stride} stop {stop}."
  return (stop,spans)

open DivisionGaps.ProbeBatch in
/-- Start after the four completed later probes. Check every possible
restart point by removing one whole interval at a time. A second pass
takes all the remaining probes in one request. Neither pass is a
receipt for individual bit tests. -/
def reportProbeResume (terms stop : ℕ) (cuts : Issued.Ranges)
    (rows : List GapPackets.Receipt) : IO Unit := do
  let some prior := GapPackets.removeOrdered 793 rows (ranges (later 4))
    | throw <| IO.userError "missing previous probes"
  let some finalRows := GapPackets.removeOrdered 793 prior (ranges (segment 4 147))
    | throw <| IO.userError "incomplete sample probe schedule"
  let some second := GapPackets.removeOrdered 793 prior (ranges (segment 4 6))
    | throw <| IO.userError "missing probes in sample 1"
  let some laterRows := GapPackets.removeOrdered 793 second (ranges (segment 6 147))
    | throw <| IO.userError "missing later samples"
  unless laterRows.map Prod.fst == finalRows.map Prod.fst &&
      (GapPackets.removeOrdered 793 second (ranges [6])).isNone &&
      (GapPackets.removeOrdered 793 second (ranges [7])).isNone do
    throw <| IO.userError "wrong sample 1 boundary"
  let take := fun ps => (GapPackets.removeOrdered 793 prior (ranges ps)).isSome
  if take [5] || take [6,6] || take [7,6] ||
      (GapPackets.removeOrdered 923 prior (ranges [6])).isSome then
    throw <| IO.userError "invalid ordered selection accepted"
  let mut remaining := prior
  let mut spans := cuts.filter fun r => !(ranges (later 4)).contains r
  let initial := Issued.volume spans
  unless prior.map Prod.fst == spans && spans.length == 976 do
    throw <| IO.userError "wrong sample restart point"
  let mut extra := 0
  for j in [4:147] do
    let p := DivisionGaps.ProbeBatch.number j
    let selected := ranges [p]
    let some kept := GapPackets.removeOrdered 793 remaining selected
      | throw <| IO.userError s!"missing sample probe {p}"
    let some size := Issued.count stop (DivisionGaps.ProbeBatch.schedule [p])
      | throw <| IO.userError s!"bad sample slices at {p}"
    spans := spans.filter fun r => !selected.contains r
    extra := extra + size
    let left := Issued.volume spans
    if j == 5 && second.map Prod.fst != spans then
      throw <| IO.userError "sample 1 removals disagree"
    unless size == Issued.volume selected && kept.map Prod.fst == spans &&
        spans.length+j+1 == 980 && extra+left == initial do
      throw <| IO.userError s!"wrong residual at probe {p}"
    IO.println s!"PairedProbeResume {terms} {j} {p} {size} {extra} {spans.length} {left}."
    remaining := kept
  unless finalRows.map Prod.fst == remaining.map Prod.fst && remaining.length == 833 do
    throw <| IO.userError "sample probe removals disagree"

open DivisionGaps.ProbeBatch in
/-- These are alternative selections from one grouped table. None
of them is evidence that the bit checker ran. A wrong word, clipped
endpoint and already removed first probe must all fail. -/
def reportProbeBatches (terms stop : ℕ) (cuts : Issued.Ranges)
    (rows : List GapPackets.Receipt) : IO Unit := do
  let a := DivisionGaps.Probes.lo 1
  let b := DivisionGaps.Probes.hi 1
  if GapPackets.confirms 923 rows [(a,b)] ||
      GapPackets.confirms 793 rows [(a,b-1)] ||
      GapPackets.confirms 793 rows [(DivisionGaps.left 0,DivisionGaps.right 0)] then
    throw <| IO.userError "false positive in sample gap table"
  for n in [0,1,2,3,4,147] do
    let ps := later n
    let selected := ranges ps
    let kept := (GapPackets.without selected rows).map Prod.fst
    let some size := Issued.count stop (DivisionGaps.ProbeBatch.schedule ps)
      | throw <| IO.userError s!"invalid schedule for {n} probes"
    unless GapPackets.confirms 793 rows selected && kept.length+n == cuts.length &&
        kept == cuts.filter (fun r => !selected.contains r) &&
        size == Issued.volume selected && Issued.volume kept+size == Issued.volume cuts do
      throw <| IO.userError s!"inconsistent selection of {n} probes"
    IO.println s!"PairedProbeBatch {terms} {n} {size} {kept.length} {Issued.volume kept}."

/-- Read the actual gap schedule. Emit all the ordered bands, including
both partial rows, and compare their folded counts with both sweeps. -/
def reportUnitSlices (I : Input) (terms depth : ℕ) (keys : List ℕ) (changes : GapRuns.Table)
    (rows : GapFrequency.Table) : IO Unit := do
  let w := DivisionGaps.width
  let mut remaining := changes.zip rows
  let mut residual : List (((ℕ × ℕ) × WordRuns) × ((ℕ × ℕ) × List (ℕ × ℕ))) := []
  for k in [0:49] do
    let start := DivisionGaps.entry k
    let stop := start+w*(4*w+5)+1
    remaining := remaining.dropWhile fun r => decide (r.1.1.2 ≤ start)
    let selected := remaining.takeWhile fun r => decide (r.1.1.1 < stop)
    unless selected.length == 21 do
      throw <| IO.userError s!"wrong gap schedule in sample {k}"
    for (((a,b),r),(bounds,bins)) in selected do
      unless bounds == (a,b) && decide (start ≤ a ∧ a < b ∧ b ≤ stop) do
        throw <| IO.userError s!"invalid division interval at {a}"
      let ts := UnitPackets.receipt (w-1) start a b
      let tally := ts.foldl Tally.visit Tally.start
      unless tally.steps == b-a && tally.runs == r && GapFrequency.bins keys tally.hits == bins do
        throw <| IO.userError s!"division slice differs from gap surveys at {a}"
      let parts := (ts.filter fun t => t.ticks != 0).map fun t =>
        let bands := String.intercalate "," (t.runs.map fun z => s!"{z.2}*{z.1.base}/{z.1.slope}")
        s!"{t.count}:{bands}"
      let body := String.intercalate " " parts
      IO.println s!"PairedUnitSlice {terms} {k} {a} {b} {body}."
      if (a,b) != (DivisionGaps.left k,DivisionGaps.right k) then
        residual := (((a,b),r),(bounds,bins)) :: residual
    remaining := remaining.drop selected.length
  -- Omit exactly the first probe per sample, independently of the
  -- native receipts. Start the packet reader at the input header.
  let expected := residual.reverse
  let cuts := expected.map fun r => r.1.1
  let stop := DivisionGaps.entry 48+w*(4*w+5)+1
  let some (u,receipts) := GapPackets.collect I id depth depth stop cuts
    | throw <| IO.userError "strict packet rejection in sample gaps"
  let output := receipts.map (GapPackets.sample keys)
  unless u.acc.steps == stop && expected.length == 980 && output.length == expected.length do
    throw <| IO.userError "incomplete sample gap traversal"
  reportProbeBatches terms stop cuts receipts
  reportProbeResume terms stop cuts receipts
  for ((counts,words),pair) in output.zip expected do
    let (a,b) := pair.1.1
    unless counts == pair do
      throw <| IO.userError s!"strict packet summaries disagree at {a}"
    let [some x,some y,some z,some t,some v,none] := words
      | throw <| IO.userError s!"invalid packet endpoints at {a}"
    IO.println s!"PairedGapSample {terms} {a} {b} {csv [x,y,z,t,v]}."

/-- Replay the 21 final division gaps in chronological order.
Test all five prefixes on these receipts. These hypothetical
selections do not count as new individual observations. -/
def reportFinalBatches (I : Input) (depth : ℕ) (keys : List ℕ)
    (changes : GapRuns.Table) (rows : GapFrequency.Table) : IO Unit := do
  let start := DivisionGaps.FinalScan.dispatch
  let w := DivisionGaps.width
  let stop := start+w*(4*w+5)+1
  let selection := (changes.zip rows).filter fun r =>
    decide (start ≤ r.1.1.1 ∧ r.1.1.2 ≤ stop)
  let cuts := selection.map fun r => r.1.1
  let some (u,receipts) := GapPackets.collect I id depth depth stop cuts
    | throw <| IO.userError "strict packet rejection in final division"
  unless cuts.length == 21 && u.acc.steps == stop &&
      receipts.map (GapPackets.summary keys) == selection do
    throw <| IO.userError "final packet summaries disagree with the gap surveys"
  let a := DivisionGaps.FinalScan.lo 1
  let b := DivisionGaps.FinalScan.hi 1
  if GapPackets.matchesRuns receipts (a,b) [(793,b-a)] ||
      GapPackets.matchesRuns receipts (a,b-1) (DivisionGaps.FinalScan.expected 1) ||
      DivisionGaps.FinalScan.accepts 2 (GapPackets.without [(a,b)] receipts) then
    throw <| IO.userError "accepted false final division receipt"
  for n in [0:5] do
    let selected := DivisionGaps.FinalScan.whole n
    let kept := (GapPackets.without selected receipts).map Prod.fst
    let some size := Issued.count stop (DivisionGaps.FinalScan.submitted n)
      | throw <| IO.userError "invalid final division slices"
    unless DivisionGaps.FinalScan.accepts n receipts && kept.length+n == cuts.length &&
        kept == cuts.filter (fun r => !selected.contains r) &&
        size == Issued.volume selected && Issued.volume kept+size == Issued.volume cuts do
      throw <| IO.userError s!"inconsistent final division prefix {n}"
    IO.println s!"PairedFinalBatch {n} {size} {kept.length} {Issued.volume kept}."

open DivisionGaps.ProbeBatch in
/-- Recompute the global intervals after the first two samples.
These comparisons concern the schedule. Only a native log can
supply the observation for each new slice. -/
def reportProbeAdvance (terms stop : ℕ) (issued : Issued.Ranges) : IO Unit := do
  let finalCuts := if terms == 49 then DivisionGaps.FinalScan.submitted 4 else []
  let prior := issued ++ DivisionGaps.windows 49 ++ finalCuts ++ DivisionGaps.ProbeBatch.schedule (later 6)
  let some before := Issued.count stop prior
    | throw <| IO.userError "invalid probe restart windows"
  let old := Issued.gaps stop prior
  unless fresh stop prior 6 9 && !(fresh stop prior 5 7) do
    throw <| IO.userError "incorrect boundary between samples 1 and 2"
  for k in [7,8,9] do
    let ps := segment 6 k
    let next := prior ++ DivisionGaps.ProbeBatch.schedule ps
    let some after := Issued.count stop next
      | throw <| IO.userError "invalid extended probe schedule"
    let kept := Issued.gaps stop next
    let selected := ranges ps
    let delta := DivisionGaps.ProbeBatch.price k-DivisionGaps.ProbeBatch.price 6
    unless after == before+delta && delta == Issued.volume selected &&
        kept.length+(k-6) == old.length &&
        kept == old.filter (fun r => !Issued.selectedGap selected r) &&
        !(fresh stop next (k-1) k) && fresh stop next k 9 do
      throw <| IO.userError s!"sample 2 schedule disagrees at {k}"
    IO.println s!"PairedProbeAdvance {terms} {k} {cutoff ps} {delta} {after} {kept.length}."

/-- Use the external prefix only to specify which gaps to measure.
The first traversal supplies the alphabet. The new cursor starts
at the header with no predicted counts or intermediate files. -/
def reportFrequencies {I : Input} (p : Observed I) (terms depth : ℕ)
    (extended : Issued.Ranges) : IO Unit := do
  let stop := p.state.acc.steps
  let schedule := (0,10774942793723948) :: extended
  let some known := Issued.count stop schedule
    | throw <| IO.userError "invalid frequency schedule"
  let holes := Issued.gaps stop schedule
  let keys := (p.state.acc.bins.toList.map Prod.fst).mergeSort (fun a b => decide (a ≤ b))
  let (q,rows) := GapFrequency.survey I keys depth stop holes
  let u := q.state
  let samePC := match p.state.pc, u.pc with
    | none, none => true
    | some l, some j => Segment.pairedMatch.same l j
    | _, _ => false
  unless samePC && u.acc.steps == stop && u.acc.runs == p.state.acc.runs &&
      decide (∀ k, read k u.stacks = read k p.state.stacks) &&
      u.acc.bins.toList.all (fun b => p.state.acc.hits b.1 == b.2) &&
      keys.all (fun z => u.acc.hits z == p.state.acc.hits z) &&
      rows.map Prod.fst == holes do
    throw <| IO.userError "frequency sweep did not rejoin the paired run"
  let mut volume := 0
  for ((a,b),bins) in rows do
    let size := (bins.map Prod.snd).sum
    unless size == b-a && decide (a < b) do
      throw <| IO.userError s!"incomplete gap frequencies at {a}"
    volume := volume+size
    let words := String.intercalate "," (bins.map fun r => s!"{r.1}*{r.2}")
    IO.println s!"PairedFrequency {terms} {a} {b} {words}."
  unless volume+known == stop do
    throw <| IO.userError "inconsistent frequency volume"
  let (last,changes) := GapRuns.survey I depth stop holes
  let v := last.state
  let sameExit := match u.pc, v.pc with
    | none, none => true
    | some l, some j => Segment.pairedMatch.same l j
    | _, _ => false
  unless sameExit && v.acc.steps == stop && v.acc.runs == u.acc.runs &&
      decide (∀ k, read k v.stacks = read k u.stacks) &&
      v.acc.bins.toList.all (fun b => u.acc.hits b.1 == b.2) &&
      keys.all (fun z => v.acc.hits z == u.acc.hits z) &&
      changes.map Prod.fst == holes do
    throw <| IO.userError "gap run sweep did not rejoin the frequency sweep"
  for (((a,b),r),(_,bins)) in changes.zip rows do
    let some first := r.first | throw <| IO.userError "missing first gap word"
    let some finalWord := r.last | throw <| IO.userError "missing last gap word"
    unless decide (bins.length ≤ r.count ∧ r.count ≤ b-a) &&
        (r.count == 1) == (bins.length == 1) &&
        bins.any (fun item => item.1 == first) && bins.any (fun item => item.1 == finalWord) do
      throw <| IO.userError s!"gap runs disagree with frequencies at {a}"
    IO.println s!"PairedGapRuns {terms} {a} {b} {r.count} {first} {finalWord}."
  reportUnitSlices I terms depth keys changes rows
  reportProbeAdvance terms stop schedule
  if terms == 49 then reportFinalBatches I depth keys changes rows

/-- Independently return to the same stop from the header. Issue all
short gaps, comparing the actual positions and lengths before crediting
the additional steps. A long gap must remain completely unchanged. -/
def reportCoverage {I : Input} (windows : Windows) (p : Observed I) (terms depth : ℕ)
    (square : ℕ × Issued.Ranges) : IO Unit := do
  let steps := p.state.acc.steps
  let xs ← windows.get
  let ranges := p.covered xs
  let some n := Issued.count steps ranges
    | throw <| IO.userError "invalid individual observation interval"
  IO.println s!"PairedCoverage terms {terms} steps {steps} distinct {n} missing {steps-n}."
  let cap := 1024
  let fill := Issued.short cap
  let gaps := p.missing xs
  let (q,blocks) := p.refill xs depth fill
  let u := q.state
  let samePC := match p.state.pc, u.pc with
    | none, none => true
    | some l, some j => Segment.pairedMatch.same l j
    | _, _ => false
  unless samePC && u.acc.steps == steps && u.acc.runs == p.state.acc.runs &&
      decide (∀ k, read k u.stacks = read k p.state.stacks) &&
      u.acc.bins.toList.all (fun b => p.state.acc.hits b.1 == b.2) &&
      p.state.acc.bins.toList.all (fun b => u.acc.hits b.1 == b.2) do
    throw <| IO.userError "gap replay failed to rejoin the paired run"
  let actual := Reissue.spans blocks
  unless actual == gaps.filter fill do
    throw <| IO.userError "wrong issued positions in gap replay"
  let extended := actual ++ ranges
  let some total := Issued.count steps extended
    | throw <| IO.userError "invalid reissued range"
  let left := Issued.gaps steps extended
  let issued := blocks.foldl (fun (a : ℕ) r => a+r.2.length) 0
  unless total == n+issued && left == gaps.filter (fun r => !fill r) do
    throw <| IO.userError "reissued intervals changed other gaps"
  let some first := left.head? | throw <| IO.userError "expected a residual interval"
  let some last := left.getLast? | throw <| IO.userError "missing final residual interval"
  let least := left.foldl (fun a r => min a (r.2-r.1)) steps
  for (pos,words) in blocks do
    IO.println s!"PairedGap {terms} {pos} {csv words}."
  IO.println s!"PairedResidual terms {terms} cap {cap} filled {blocks.length} issued {issued} distinct {total} missing {steps-total} gaps {left.length} first {first.1} last {last.2-1} shortest {least}."
  let through := square.1
  let union := square.2 ++ extended
  let some finalCount := Issued.count steps union
    | throw <| IO.userError "invalid square coverage"
  let added := through-first.1
  unless decide (first.1 < through ∧ through < first.2) && finalCount == total+added &&
      Issued.gaps steps union == ((through,first.2) :: left.tail) do
    throw <| IO.userError "wrong residual after extending square prefix"
  IO.println s!"PairedPrefix terms {terms} through {through} added {added} distinct {finalCount} missing {steps-finalCount} gaps {left.length}."
  reportFrequencies p terms depth extended

/-- Run every label separately. Split the output into bounded pieces
so even the entire prefix through buildScale fits the observer. -/
def literalRange {I : Input} (windows : Windows) (p : Observed I) (len : ℕ) : IO (Observed I) := do
  let mut cur := p
  for i in List.range ((len+1023)/1024) do
    let n := min 1024 (len-1024*i)
    let r := cur.observe n
    unless r.2.length == n && r.1.state.acc.steps == cur.state.acc.steps+n do
      throw <| IO.userError s!"short literal range at {cur.state.acc.steps}"
    windows.modify fun ws => (cur.state.acc.steps,r.1.state.acc.steps) :: ws
    reportLiteral cur.state.acc.steps r.2
    cur := r.1
  return cur

/-- Recover the first dispatch from live register heights. The quotient
grows at the end of comparison. Only the last rewind returns directly
to the next dispatch. The probes lie strictly inside the factor word. -/
def scanAddress (s : Active) (w failAt : ℕ) (sample forward : Bool)
    (words : List ℕ) : IO (ℕ × ℕ × ℕ) := do
  let height := fun k => tapeHeight (read k s.stacks)
  let left := height (if sample then slot .d else lag .factor)
  let q := height (if sample then slot .g else lag .quo)
  let i := w-left-1
  let div := q != 0
  let dispatch := words[9]? == some 6 || words[9]? == some 7
  let scan := if forward then (if div && q != i then 2 else 0)
              else if div && dispatch then 3 else 1
  let stride := if div then 4*w+5 else 2*w+3
  let offset := i*stride+(scan+1)*(w+1)
  let emptyWord := if div && scan == 0 then 28 else 5
  unless decide (0 < left ∧ left+1 < w ∧ offset ≤ failAt) &&
      (!div || q == (if scan == 0 then i else i+1)) &&
      dispatch == (scan == (if div then 3 else 1)) && words[8]? == some emptyWord do
    throw <| IO.userError s!"inconsistent column registers at {failAt}"
  return (failAt-offset,i,scan)

/-- The accumulator of a negative product may have a separate top
bit. Stop at the first long run, even when it is penultimate. -/
def beforePadding (w : ℕ) : Tape → ℕ
  | [] => 0
  | (_,n) :: xs =>
    if w/2 < n.size 0 then 0 else n.size 0 + beforePadding w xs

/-- The division call on the empty-core branch, inside the sample
loop. Check both endpoints against their actual signed routine phases. -/
def sampleDivisionPC (x : Routines.DivPhase) : Label pairedBody.Lbl :=
  let arm : pairedSample.Lbl := .inr (.inl (.inr (.inl (.inl x))))
  let row : (SampleSweep.emit pairedSample).Lbl := .inr (.inr (.inl arm))
  let sw : pairedSweep.Lbl := .inr (.inr (.inl (.inr row)))
  pairedSite.right.left.addr (.inl (.inr (.inr sw)))

/-- Check every row from the live dispatch. Compare with a separate
seek all the way through the failed dispatch. This does not change
the windows credited for individual execution. -/
def checkUnitPass {I : Input} (row : Observed I) (w depth : ℕ) : IO Unit := do
  let start := row.state.acc.steps
  let src := fun k => read k row.state.stacks
  unless row.state.pc.any (Segment.pairedMatch.same (sampleDivisionPC (.run false false .start))) &&
      w == DivisionGaps.width && (src (slot .a)).isEmpty &&
      src (slot .d) == (signed w 1).reverse &&
      src (slot .b) == signed w 1 && src (slot .c) == signed w 0 &&
      (src (slot .e)).isEmpty && (src (slot .f)).isEmpty && (src (slot .g)).isEmpty do
    throw <| IO.userError s!"unexpected unit operands at {start}"
  let some u := UnitPackets.check (w-1) row.state
    | throw <| IO.userError s!"unit packets rejected at {start}"
  let len := w*(4*w+5)+1
  let first := row.seek depth 1
  let finish := row.seek depth len
  let v := finish.state
  let localRuns := first.checkpoint.runSlice finish.checkpoint
  unless first.state.acc.steps == start+1 && localRuns == ⟨some 6,some 5,13*w⟩ do
    throw <| IO.userError s!"wrong unit division runs at {start}"
  let some l := v.pc | throw <| IO.userError s!"halt at unit exit from {start}"
  let dst := fun k => read k u.stacks
  unless Segment.pairedMatch.same l (sampleDivisionPC (.dropR false false)) &&
      u.pc.any (Segment.pairedMatch.same l) && u.acc.steps == start+len &&
      v.acc.steps == u.acc.steps && u.acc.runs == v.acc.runs &&
      u.acc.bins.toList.all (fun b => v.acc.hits b.1 == b.2) &&
      v.acc.bins.toList.all (fun b => u.acc.hits b.1 == b.2) &&
      decide (∀ k, dst k = read k v.stacks) &&
      (dst (slot .a)).isEmpty && (dst (slot .d)).isEmpty && dst (slot .b) == signed w 1 &&
      dst (slot .c) == signed w 0 && (dst (slot .e)).isEmpty &&
      (dst (slot .f)).isEmpty && dst (slot .g) == signed w 1 do
    throw <| IO.userError s!"unit packets disagree at {start+len}"
  let xs := UnitPackets.packets (w-1)
  let counts := csv (xs.map fun x => x.2.count)
  let mut rows : List String := []
  for x in xs do
    unless x.2.runs.all (fun b => b.1.slope == 0) do
      throw <| IO.userError "varying unit row"
    rows := String.intercalate "," (x.2.runs.map fun b => s!"{b.2}*{b.1.base}") :: rows
  let words := String.intercalate " " rows.reverse
  IO.println s!"PairedUnit {start} {u.acc.steps} {counts} {words}."

/-- Require a single strictly accepted packet across all periodic
probes of this pass. The other traversal starts back at dispatch.
No middle position is added to the individual observation windows. -/
def checkMiddle {I : Input} (row : Observed I) (w depth : ℕ) (sample div : Bool) : IO Unit := do
  let start := row.state.acc.steps
  let stride := if div then 4*w+5 else 2*w+3
  let d := MiddleCycle.margin
  let n := w-2*d
  let first := (row.seek depth (d*stride)).state
  let some l := row.state.pc | throw <| IO.userError "missing dispatch"
  unless decide (0 < n) && first.acc.steps == start+d*stride &&
      first.pc.any (Segment.pairedMatch.same l) do
    throw <| IO.userError s!"wrong middle entry from {start}"
  let some (file,t) := MiddleCycle.discover first depth (n-1)
    | throw <| IO.userError s!"no single affine cycle from {first.acc.steps}"
  let xs := MiddleCycle.submission depth t
  let some u := xs.foldl (acceptPacket pairedCode Segment.pairedMatch) (some first)
    | throw <| IO.userError s!"middle packet rejected from {first.acc.steps}"
  let v := (row.seek depth ((w-d)*stride)).state
  unless t.count == n && t.ticks == n*stride && u.acc.steps == start+(w-d)*stride &&
      u.pc.any (Segment.pairedMatch.same l) && v.pc.any (Segment.pairedMatch.same l) &&
      u.acc.steps == v.acc.steps && u.acc.runs == v.acc.runs &&
      u.acc.bins.toList.all (fun b => v.acc.hits b.1 == b.2) &&
      v.acc.bins.toList.all (fun b => u.acc.hits b.1 == b.2) &&
      u.stacks == file && decide (∀ k, read k file = read k v.stacks) do
    throw <| IO.userError s!"middle cycle disagrees at {v.acc.steps}"
  if sample then
    let period := w*w
    let k := (start+period-1-(period/3+w/5))/period
    unless k%4 == 0 && decide (k+4 ≤ 196) && t.ticks == MiddleCycle.sampleLength do
      throw <| IO.userError "invalid middle sample period"
    for p in [k:k+4] do
      let lo := DivisionGaps.Probes.lo p
      let hi := DivisionGaps.Probes.hi p
      unless first.acc.steps == MiddleCycle.sampleStart p &&
          decide (first.acc.steps ≤ lo ∧ lo < hi ∧ hi ≤ u.acc.steps) &&
          t.countBetween 793 (lo-first.acc.steps) (hi-first.acc.steps) == hi-lo do
        throw <| IO.userError s!"middle frequency disagrees at probe {p}"
  let body := String.intercalate "," (t.runs.map fun b => s!"{b.2}*{b.1.base}/{b.1.slope}")
  IO.println s!"PairedMiddle {start} {first.acc.steps} {u.acc.steps} {n} {body}."

/-- Start from the checkpoint preceding the first probe of this pass.
The probe supplied only the dispatch position and register selection.
Inspect all significant operand columns, rounded up in groups of 1024. -/
def firstPass {I : Input} (windows : Windows) (p : Observed I) (w depth start : ℕ)
    (sample div : Bool) : IO (Observed I) := do
  let row := p.seek depth (start-p.state.acc.steps)
  let some l := row.state.pc | throw <| IO.userError "halt before factor dispatch"
  let tape := fun k => read k row.state.stacks
  let f := if sample then slot .d else lag .factor
  let b := if sample then slot .b else lag .rhs
  let c := if sample then slot .c else lag .aout
  let q := if sample then slot .g else lag .quo
  let low := ((beforePadding w (tape b)+4+1023)/1024)*1024
  unless row.state.acc.steps == start && tapeHeight (tape f) == w &&
      tapeHeight (tape b) == w && tape c == signed w 0 && (tape q).isEmpty &&
      decide (low+4 < w ∧ low ≤ 65536) do
    throw <| IO.userError s!"invalid first row at {start}"
  if sample then
    unless div do throw <| IO.userError s!"expected division at {start}"
    checkUnitPass row w depth
  if div && !sample then
    let magnitude := signed w DivisionGaps.FinalScan.operand
    unless start == DivisionGaps.FinalScan.dispatch && tape f == magnitude.reverse &&
        tape b == magnitude do
      throw <| IO.userError "unexpected final division operands or dispatch"
  checkMiddle row w depth sample div
  let some r := Passage.firstRow row w low div
    | throw <| IO.userError s!"first row has nonconstant interior at {start}"
  let after := fun k => read k r.next.state.stacks
  let high := (tape f).head?.map Prod.fst == some true
  unless r.next.state.pc.any (Segment.pairedMatch.same l) &&
      r.next.state.acc.steps == start+(if div then 4*w+5 else 2*w+3) &&
      tapeHeight (after f) == w-1 && after b == tape b &&
      after c == (if high then tape b else signed w 0) &&
      after q == (if div then signed 1 0 else []) &&
      (after (if sample then slot .e else lag .saved)).isEmpty &&
      (after (if sample then slot .f else lag .result)).isEmpty do
    throw <| IO.userError s!"bad first row return at {start}"
  let mut fields : List String := []
  for part in r.parts do
    match part with
    | .issued xs => fields := runString xs :: fields
    | .repeated n z =>
      unless n == w-low-4 do
        throw <| IO.userError "incorrect first row interior length"
      fields := toString z :: fields
  let words := String.intercalate " " fields.reverse
  issuedStrips windows start r.parts
  IO.println s!"PairedFirst {start} {low} {words}."
  return r.next

/-- Two factor bits remain. A negative factor can affect both high
bits of the accumulator. Issue those columns on both scans and feed
the returned file directly to the last dispatch. -/
def penultimatePass {I : Input} (windows : Windows) (p : Observed I) (w depth start : ℕ)
    (sample div : Bool) : IO (Observed I) := do
  let stride := if div then 4*w+5 else 2*w+3
  let pos := start+(w-2)*stride
  let row := p.seek depth (pos-p.state.acc.steps)
  let some l := row.state.pc | throw <| IO.userError "halt before penultimate row"
  let f := if sample then slot .d else lag .factor
  let b := if sample then slot .b else lag .rhs
  let c := if sample then slot .c else lag .aout
  let q := if sample then slot .g else lag .quo
  let saved := if sample then slot .e else lag .saved
  let result := if sample then slot .f else lag .result
  let tape := fun k => read k row.state.stacks
  let low := max (beforePadding w (tape b)) (beforePadding w (tape c)) + 4
  unless row.state.acc.steps == pos && tapeHeight (tape f) == 2 &&
      tapeHeight (tape q) == (if div then w-2 else 0) &&
      tapeHeight (tape b) == w && tapeHeight (tape c) == w &&
      (tape saved).isEmpty && (tape result).isEmpty && decide (low+4 < w ∧ low ≤ 65536) do
    throw <| IO.userError s!"unexpected penultimate row at {pos}"
  let some r := Passage.firstRow row w low div
    | throw <| IO.userError s!"nonconstant penultimate padding at {pos}"
  let after := fun k => read k r.next.state.stacks
  unless r.next.state.pc.any (Segment.pairedMatch.same l) &&
      r.next.state.acc.steps == start+(w-1)*stride &&
      tapeHeight (after f) == 1 && after b == tape b && tapeHeight (after c) == w &&
      (after saved).isEmpty && (after result).isEmpty &&
      tapeHeight (after q) == (if div then w-1 else 0) do
    throw <| IO.userError s!"penultimate row failed to rejoin the last at {pos}"
  let mut fields : List String := []
  for part in r.parts do
    match part with
    | .issued xs => fields := csv xs :: fields
    | .repeated n z =>
      unless n == w-low-4 do
        throw <| IO.userError "incorrect penultimate padding length"
      fields := toString z :: fields
  let words := String.intercalate " " fields.reverse
  issuedStrips windows pos r.parts
  IO.println s!"PairedPenult {start} {pos} {low} {words}."
  return r.next

def lastPass {I : Input} (windows : Windows) (p : Observed I) (w depth start : ℕ)
    (sample div : Bool) : IO (Observed I) := do
  let stride := if div then 4*w+5 else 2*w+3
  let pos := start+(w-1)*stride
  let row := p.seek depth (pos-p.state.acc.steps)
  let tape := fun k => read k row.state.stacks
  let factor := tape (if sample then slot .d else lag .factor)
  let q := tape (if sample then slot .g else lag .quo)
  let y := tape (if sample then slot .b else lag .rhs)
  let d := tape (if sample then slot .c else lag .aout)
  let low := max (beforePadding w y) (beforePadding w d) + 4
  unless row.state.acc.steps == pos && tapeHeight factor == 1 &&
      tapeHeight q == (if div then w-1 else 0) && tapeHeight y == w && tapeHeight d == w &&
      decide (low+4 < w ∧ low ≤ 65536) do
    throw <| IO.userError s!"unexpected last column row at {pos}"
  let some r := Passage.lastRow row w low div
    | throw <| IO.userError s!"nonconstant padding at {pos}"
  let after := fun k => read k r.next.state.stacks
  unless r.next.state.acc.steps == start+w*stride+1 &&
      (after (if sample then slot .d else lag .factor)).isEmpty &&
      after (if sample then slot .b else lag .rhs) == y &&
      (after (if sample then slot .e else lag .saved)).isEmpty &&
      (after (if sample then slot .f else lag .result)).isEmpty &&
      (!div || (after (if sample then slot .g else lag .quo) == signed w 1 &&
        after (if sample then slot .c else lag .aout) == signed w 0)) do
    throw <| IO.userError s!"bad arithmetic exit at {r.next.state.acc.steps}"
  let mut fields : List String := []
  for part in r.parts do
    match part with
    | .issued xs => fields := csv xs :: fields
    | .repeated n z =>
      unless n == w-low-4 do
        throw <| IO.userError "incorrect padding length"
      fields := toString z :: fields
  let words := String.intercalate " " fields.reverse
  issuedStrips windows pos r.parts
  IO.println s!"PairedLast {start} {pos} {low} {words}."
  return r.next

/-- A speculative seek locates the first dispatch. Continue from the
observed first row and check that it reaches the same live stacks. -/
def enterPass {I : Input} (windows : Windows) (p peek : Observed I) (w depth : ℕ) : IO (Observed I) := do
  let some l := peek.state.pc | throw <| IO.userError "halt before a scan"
  let .take key _ := pairedCode l | throw <| IO.userError "expected a scan label"
  let forward := key == slot .b || key == lag .rhs
  let sample := key == slot .b || key == slot .e
  let height := tapeHeight (read key peek.state.stacks)
  let failAt := peek.state.acc.steps + height
  let (_,_,words) := peek.scanWindow depth height
  let (start,_,_) ← scanAddress peek.state w failAt sample forward words
  let div := !(read (if sample then slot .g else lag .quo) peek.state.stacks).isEmpty
  let first ← firstPass windows p w depth start sample div
  let pre := first.seek depth (peek.state.acc.steps-first.state.acc.steps)
  unless pre.state.pc.any (Segment.pairedMatch.same l) &&
      pre.state.acc.steps == peek.state.acc.steps && pre.state.stacks == peek.state.stacks &&
      pre.state.acc.runs == peek.state.acc.runs &&
      peek.state.acc.bins.toList.all (fun b => pre.state.acc.hits b.1 == b.2) do
    throw <| IO.userError s!"first row did not rejoin the scan at {peek.state.acc.steps}"
  return pre

/-- Check both ends of the edge, including stacks outside arithmetic.
These probes are inside a band that returns to the very same label. -/
def checkProbe {I : Input} (view : PairedView) (j z : ℕ) (p : Observed I) : IO Unit := do
  let some x := view.lookup pairedCode j | throw <| IO.userError "missing scan view"
  let some l := p.state.pc | throw <| IO.userError "unexpected halt at probe"
  let y := expose pairedCode l p.state.stacks
  unless Segment.pairedMatch.same l x.label && x.source == p.state.stacks &&
      x.result.1.any (Segment.pairedMatch.same l) && y.result.1.any (Segment.pairedMatch.same l) &&
      x.result.2 == y.result.2 && x.code == z do
    throw <| IO.userError s!"indexed configuration mismatch at {p.state.acc.steps}"

structure ColumnPass where
  start : ℕ
  tag : ℕ
  div : Bool

def ColumnPass.stop (p : ColumnPass) (w : ℕ) :=
  p.start + w*(if p.div then 4*w+5 else 2*w+3)

/-- Each row starts at a successful dispatch. The failed dispatch
belongs to the following gap, including after the last division. -/
def columnPlan (ps : List ColumnPass) (w steps : ℕ) : IO TagPattern.Script := do
  let mut base := 0
  let mut rev : TagPattern.Script := []
  for p in ps do
    unless decide (base < p.start ∧ p.stop w < steps) do
      throw <| IO.userError s!"overlapping or incomplete column pass at {p.start}"
    rev := (w,TagPattern.columnLine w p.tag p.div) :: TagPattern.gap (p.start-base) rev
    base := p.stop w
  return (TagPattern.gap (steps-base) rev).reverse

def reportOrder (ps : List ColumnPass) (w steps : ℕ) : IO Unit := do
  let mut base := 0
  for p in ps do
    let scans := if p.div then 4 else 2
    IO.println s!"PairedOrder {p.start} gap {p.start-base} tag {p.tag} scans {scans} end {p.stop w}."
    base := p.stop w
  IO.println s!"PairedOrder halt {steps} gap {steps-base}."

open DivisionGaps.Probes in
/-- Compare chained and direct seeks at every slice boundary. The
six pairs come from the live stacks in the native request order.
These grouped observations leave the individual ledger unchanged. -/
def reportProbeCuts {I : Input} (post : Observed I) (p depth : ℕ) : IO Unit := do
  let keys := [slot .d,slot .b,slot .c,slot .e,slot .f,slot .g]
  let mut cur := post
  for j in [0:DivisionGaps.Probes.parts p+1] do
    let target := boundary p j
    let after := if j < DivisionGaps.Probes.parts p then some (j,0,0,0) else none
    let before := if j = 0 then none else
      let x := target-1-boundary p (j-1)
      some (j-1,x/8192,x%8192/256,x%256)
    unless locate p target == after && locate p (target-1) == before &&
        DivisionGaps.Probes.direct target == after.map (Prod.mk p) &&
        DivisionGaps.Probes.direct (target-1) == before.map (Prod.mk p) do
      throw <| IO.userError s!"wrong bit ownership at {target}"
    if j < DivisionGaps.Probes.parts p then
      let len := boundary p (j+1)-target
      for k in [255,256,8191,8192,len/2,len-8192,len-256] do
        let address := (p,j,k/8192,k%8192/256,k%256)
        unless decide (k < len) && DivisionGaps.Probes.direct (target+k) == some address do
          throw <| IO.userError s!"wrong interior address at {target+k}"
    let next := cur.seek depth (target-cur.state.acc.steps)
    let u := next.state
    let v := (post.seek depth (target-lo p)).state
    let some l := u.pc | throw <| IO.userError s!"halt at probe {p} cut {j}"
    unless u.acc.steps == target && v.acc.steps == target &&
        v.pc.any (Segment.pairedMatch.same l) &&
        decide (∀ key, read key u.stacks = read key v.stacks) do
      throw <| IO.userError s!"probe seeks disagree at {target}"
    let fields := keys.flatMap fun key =>
      let t := read key u.stacks
      [tapeHeight t,tapeHeight (t.takeWhile fun b => !b.1)]
    IO.println s!"PairedProbeCut {p} {j} {target} {csv fields}."
    cur := next
  unless cur.state.acc.steps == hi p do
    throw <| IO.userError s!"short probe traversal at {p}"

/-- Follow the 56 native intervals on the reconstruction registers,
then issue the suffix literally. Compare every stack at both joins. -/
def reportFinalCuts {I : Input} (post : Observed I) (k depth : ℕ) : IO Unit := do
  let keys := [lag .factor,lag .rhs,lag .aout,lag .saved,lag .result,lag .quo]
  let lo := DivisionGaps.FinalScan.lo k
  let mid := DivisionGaps.FinalScan.pivot k
  let hi := DivisionGaps.FinalScan.hi k
  let probe := 10094+k
  let mut cur := post
  for j in [0:57] do
    let target := DivisionGaps.FinalScan.boundary k j
    let next := cur.seek depth (target-cur.state.acc.steps)
    let u := next.state
    let v := (post.seek depth (target-lo)).state
    let some l := u.pc | throw <| IO.userError s!"halt at final cut {target}"
    unless u.acc.steps == target && v.acc.steps == target &&
        v.pc.any (Segment.pairedMatch.same l) && u.acc.runs == v.acc.runs &&
        decide (∀ key, read key u.stacks = read key v.stacks) do
      throw <| IO.userError s!"final seeks disagree at {target}"
    let fields := keys.flatMap fun key =>
      let t := read key u.stacks
      [tapeHeight t,tapeHeight (t.takeWhile fun b => !b.1)]
    IO.println s!"PairedFinalCut {probe} {j} {target} {csv fields}."
    cur := next
  let (out,words) := cur.observe (hi-mid)
  let v := (post.seek depth (hi-lo)).state
  let some l := out.state.pc | throw <| IO.userError "halt on final division suffix"
  unless cur.state.acc.steps == mid && out.state.acc.steps == hi && v.acc.steps == hi &&
      words == DivisionGaps.FinalScan.suffix k && v.pc.any (Segment.pairedMatch.same l) &&
      out.state.acc.runs == v.acc.runs &&
      decide (∀ key, read key out.state.stacks = read key v.stacks) do
    throw <| IO.userError s!"final division suffix disagrees at {hi}"
  IO.println s!"PairedFinalTail {probe} {mid} {hi} [{csv words}]."

/-- Recheck the entire interval after each probe. Its right endpoint
is the first instruction of the failed-read window. This run does not
extend the individual ledger. -/
def reportInterior {I : Input} (post : Observed I) (k lo hi depth start i scan : ℕ)
    (sample : Bool) : IO Unit := do
  let some gap := Interior.readGap post lo hi 65536
    | throw <| IO.userError s!"scan interior failed at {lo}"
  let runs := Interior.encode gap.parts
  let direct := (post.seek depth (hi-lo)).state
  let reached := gap.next.state
  let some l := direct.pc | throw <| IO.userError s!"halt inside scan at {hi}"
  unless reached.pc.any (Segment.pairedMatch.same l) && direct.acc.steps == hi &&
      reached.acc.runs == direct.acc.runs &&
      decide (∀ key, read key reached.stacks = read key direct.stacks) do
    throw <| IO.userError s!"scan did not rejoin the window at {hi}"
  let ps := strictSlice pairedCode Segment.pairedMatch depth (hi-lo) post.state
  let some accepted := ps.foldl (acceptPacket pairedCode Segment.pairedMatch) (some post.state)
    | throw <| IO.userError s!"strict scan rejection at {lo}"
  let some packed := Interior.singleRows ps
    | throw <| IO.userError s!"unexpected packet row count at {lo}"
  unless Interior.canonicalRuns packed && Interior.canonicalRuns runs &&
      packed == runs && accepted.acc.steps == hi &&
      accepted.pc.any (Segment.pairedMatch.same l) &&
      decide (∀ key, read key accepted.stacks = read key direct.stacks) do
    throw <| IO.userError s!"packet scan disagrees with ordered bands at {lo}"
  unless sample == decide (k < 196) do
    throw <| IO.userError s!"wrong division sample phase at {lo}"
  if sample then
    unless lo == DivisionGaps.Probes.lo k && hi == DivisionGaps.Probes.hi k &&
        start == DivisionGaps.Probes.start k && i == DivisionGaps.Probes.index k &&
        scan == DivisionGaps.Probes.phase k && runs == [(793,hi-lo)] do
      throw <| IO.userError s!"sample interior disagrees with the local row at {lo}"
    reportProbeCuts post k depth
  if 10094 ≤ k then
    let j := k-10094
    unless decide (j < 4) && lo == DivisionGaps.FinalScan.lo j &&
        hi == DivisionGaps.FinalScan.hi j && start == DivisionGaps.FinalScan.dispatch &&
        i == DivisionGaps.FinalScan.index j && scan == DivisionGaps.FinalScan.phase j &&
        runs == DivisionGaps.FinalScan.expected j do
      throw <| IO.userError s!"final probe schedule or action mismatch at {lo}"
    reportFinalCuts post j depth
  let words := String.intercalate "," (runs.map fun (z,n) => s!"{z}*{n}")
  IO.println s!"PairedInterior {k} {lo} {hi} {words}."

/-- The same progression from the header for all phases. Peek 4096
instructions into an uncut band, then actually issue that instruction.
The first read tells us which tape will be exhausted. Its current
height locates the failed read without using a predicted row start. -/
def scanProbes {I : Input} (p : Observed I) (w depth stop : ℕ)
    (passes : IO.Ref (List ColumnPass)) (windows : Windows) : IO (Observed I) := do
  let period := w*w
  let offset := period/3+w/5
  let first := (p.state.acc.steps+period-1-offset)/period
  let last := (stop+period-1-offset)/period
  let mut cur := p
  let mut entering := true
  for k in [first:last] do
    let pos := offset+k*period
    let peek := cur.seek depth (pos-4096-cur.state.acc.steps)
    let pre ← if entering then enterPass windows cur peek w depth else pure peek
    let tile := pre.preview depth
    let view := pre.previewView depth
    let q := (Queries.mk [4096] []).visit tile
    let [predicted] := q.rev | throw <| IO.userError "missing lookahead word"
    let (edge,lead) := pre.observe 3839
    checkProbe view 3839 predicted edge
    let (before,lastWord) := edge.observe 1
    unless lead.length == 3839 && lead.all (· == predicted) && lastWord == [predicted] &&
        before.state.acc.steps == pre.state.acc.steps+3840 do
      throw <| IO.userError s!"short or nonconstant scan before {pos}"
    IO.println s!"PairedLead {pre.state.acc.steps} 3840 {predicted} {before.state.acc.steps}."
    -- Decode and issue each of the last 256 preceding instructions.
    -- A forecast is only a proposal. Each file must pass its own guard.
    let some point := before.feed (List.replicate 256 predicted)
      | throw <| IO.userError s!"guarded replay failed before {pos}"
    checkProbe view 4096 predicted point
    let some l := point.state.pc | throw <| IO.userError "halt inside column pass"
    let grouped := pre.seek depth 4096
    unless before.state.acc.steps + 256 == pos && grouped.state.pc.any (Segment.pairedMatch.same l) &&
        grouped.state.stacks == point.state.stacks && grouped.state.acc.runs == point.state.acc.runs &&
        grouped.state.acc.steps == pos do
      throw <| IO.userError s!"guarded and grouped states disagree at {pos}"
    IO.println s!"PairedApproach {before.state.acc.steps} 256 {predicted} {pos}."
    let .take key _ := pairedCode l | throw <| IO.userError "expected a column read"
    let forward := key == slot .b || key == lag .rhs
    let rewind := key == slot .e || key == lag .saved
    let height := tapeHeight (read key point.state.stacks)
    let failAt := pos+height
    let radius := 4096
    let (next,probe,window) := point.boundary depth height radius
    let words := (window.drop (radius-8)).take 17
    let [z] := probe | throw <| IO.userError "missing column instruction"
    unless pre.state.acc.steps+4096 == pos && point.state.acc.steps == pos &&
        decide (4096 < tile.ticks) && q.gaps.isEmpty && q.rev == [z] &&
        (forward || rewind) && decide (radius < height ∧ height ≤ w ∧ failAt+radius+1 ≤ stop) do
      throw <| IO.userError s!"column query failed at {pos}"
    unless window.length == 2*radius+1 && words.length == 17 &&
        next.state.acc.steps == failAt+radius+1 do
      throw <| IO.userError s!"short scan end at {failAt}"
    windows.modify fun ws =>
      (pre.state.acc.steps,pos+1) :: (failAt-radius,next.state.acc.steps) :: ws
    IO.println s!"PairedBoundary {failAt} {radius} {runString window}."
    let sample := key == slot .b || key == slot .e
    let (start,i,scan) ← scanAddress point.state w failAt sample forward words
    let dir := if forward then "F" else "R"
    IO.println s!"PairedScan {pos} {dir} {z} {failAt} {start} {i} {scan} {csv words}."
    let div := !(read (if sample then slot .g else lag .quo) point.state.stacks).isEmpty
    let post := (point.observe 1).1
    reportInterior post k (pos+1) (failAt-radius) depth start i scan sample
    if entering && sample then
      -- Test the entire interior on the live file. This grouped test
      -- makes no change to the list of individually issued positions.
      let t := k/4
      let lo := pos+1
      let hi := failAt-radius
      unless div && k%4 == 0 && decide (t < 49) && w == DivisionGaps.width &&
          start == DivisionGaps.entry t && i == DivisionGaps.row t && scan == DivisionGaps.scan t &&
          lo == DivisionGaps.left t && hi == DivisionGaps.right t &&
          DivisionGaps.accepts post t do
        throw <| IO.userError s!"sample division gap failed after {pos}"
      IO.println s!"PairedDivGap {t} {lo} {hi} {start} {i} {scan} 793."
    if entering then
      passes.modify fun ps => ⟨start,if sample then 1 else 3,div⟩ :: ps
    let past := start + w*(if div then 4*w+5 else 2*w+3) + 1
    entering := decide (past ≤ pos+period)
    if pos+period < past then
      cur := next
    else
      unless decide (past ≤ stop) do
        throw <| IO.userError "column pass straddles stop"
      let last ← penultimatePass windows next w depth start sample div
      cur ← lastPass windows last w depth start sample div
  return cur

/-- Recover complete steps from the submitted bands. Check both ends
of each gap in the tranche 80 width coverage and interior positions.
Use the original ten registers for the route and keep all parked
stacks from the live file. These probes add no dispatch intervals. -/
def checkPacketViews (s : Active) (vs : List PairedView) : IO Unit := do
  let route := widthRoute 66283 0 (fun _ => [])
  let pos := s.acc.steps
  let gaps : List (ℕ × ℕ) := [(289975032610,582433430571360),(582446611078478,10774800961130038)]
  let js := gaps.flatMap fun (a,b) => [a-1,a,(a+b)/2,b-1,b].map (· - pos)
  let ranks := (widthProbes 0 route.ticks ++ js).eraseDups
  let lookup := findShot pairedCode vs
  unless vs.length == 12 && (lookup route.ticks).isNone do
    throw <| IO.userError "incorrect packet index extent"
  let agrees (v : File Bus) (u : Packed.Memory SampleSweep.Reg) (k : Bus) :=
    if widthRegisters.contains k then
      match wire.inv k with
      | some r => read k v == pack (u r)
      | none => false
    else read k v == read k s.stacks
  let mut words : List ℕ := []
  for j in ranks do
    let some x := lookup j | throw <| IO.userError "missing packet view"
    let y := route.point j
    let dst := if j+1 == route.ticks then route.finish else (route.point (j+1)).2
    unless Segment.pairedMatch.same x.label (Segment.widthLabel pairedSite y.1) &&
        decide (∀ k, agrees x.source y.2 k = true ∧ agrees x.result.2.1 dst k = true) &&
        WidthPackets.readWord (WidthPackets.plan 66283) j == some x.code do
      throw <| IO.userError s!"incorrect packet view at {pos+j}"
    words := x.code :: words
  IO.println s!"WidthViews start {pos} probes {ranks.length} words {csv words.reverse}."

/-- Check the full width submission from the live entry. A strict
failure stops this test before a long individual retry is possible.
Exercise the retry separately on the three setup instructions. -/
def checkWidthPackets {I : Input} (start mask : Observed I) : IO Unit := do
  let p : Tandem I := ⟨start.checkpoint,start.checkpoint,rfl⟩
  let accept := acceptPacket pairedCode Segment.pairedMatch
  let a := some start.state
  let xs := WidthPackets.plan 66283
  let some head := xs.head? | throw <| IO.userError "missing width setup"
  let some setup := accept a head | throw <| IO.userError "rejected width setup"
  let clipped : Packet := (.flat,⟨[(⟨-1,2⟩,5)],2⟩)
  let pair : Packet := (.literal,⟨[(Span.one,5),(Span.one,9)],1⟩)
  let wrong : Packet := (.literal,⟨[(Span.one,5),(Span.one,7)],1⟩)
  let rebuilt := p.repack 256 [clipped,pair]
  let some recut := rebuilt.foldl accept a | throw <| IO.userError "strict setup rejected"
  unless Tandem.sameWords rebuilt [clipped,pair] && !(Tandem.sameWords rebuilt [clipped,wrong]) &&
      recut.acc.steps == p.time+3 && recut.stacks == setup.stacks do
    throw <| IO.userError "incorrect strict setup regrouping"
  let some retry := p.receive [clipped,pair] | throw <| IO.userError "failed width retry"
  unless (accept a clipped).isNone && retry.stacks == setup.stacks &&
      retry.acc.steps == p.time+3 && retry.acc.runs == setup.acc.runs &&
      (p.receive [clipped,wrong,head]).isNone do
    throw <| IO.userError "incorrect handling of unsupported width packets"
  let some (same,get) := p.indexWindow [clipped,pair] 128
    | throw <| IO.userError "failed retry index"
  let some (cut,empty) := p.indexWindow [] 0
    | throw <| IO.userError "failed empty index"
  unless same.stacks == retry.stacks && same.acc.steps == retry.acc.steps &&
      (List.range 3).map (fun j => (get j).map Shot.code) == [some 5,some 5,some 9] &&
      (get 3).isNone && (p.indexWindow [clipped,wrong,head] 128).isNone &&
      cut.acc.steps == p.time && (empty 0).isNone do
    throw <| IO.userError "incorrect bounds or partial index on retry"
  let some v := WidthPackets.check start.state
    | throw <| IO.userError "rejected full width submission"
  let index := indexPackets pairedCode Segment.pairedMatch start.state
  let some (u,vs) := index xs | throw <| IO.userError "rejected width index"
  unless u.acc.steps == v.acc.steps && u.stacks == v.stacks &&
      u.acc.runs == v.acc.runs && (index (xs ++ [wrong])).isNone &&
      (index [head,clipped]).isNone do
    throw <| IO.userError "packet index accepted an invalid continuation"
  checkPacketViews start.state vs
  let bands := (xs.map fun x => x.2.runs.length).sum
  let w := tapeHeight (read (slot .pw) v.stacks)
  unless v.pc.isSome && v.acc.steps == mask.state.acc.steps &&
      v.acc.steps == p.time + finishCost 66283 0 && v.acc.runs == mask.state.acc.runs &&
      decide (∀ k, read k v.stacks = read k mask.state.stacks) &&
      v.acc.bins.toList.all (fun b => mask.state.acc.hits b.1 == b.2) &&
      mask.state.acc.bins.toList.all (fun b => v.acc.hits b.1 == b.2) do
    throw <| IO.userError "different width results at the mask reader"
  IO.println s!"WidthPackets start {p.time} packets {xs.length} bands {bands} stop {v.acc.steps} width {w}."

def throughSamples (I : Input) (passes : IO.Ref (List ColumnPass)) (windows : Windows) :
    IO (Observed I) := do
  let start ← literalRange windows (Recorder.start I selected) (Segment.widthBoundary 0)
  let mask := start.seek 256 (finishCost 66283 0)
  checkWidthPackets start mask
  unless read (slot .pw) mask.state.stacks == pack (Packed.block true (Reader.pairWidth 0 0)) do
    throw <| IO.userError "wrong width before mask"
  -- Reader, transfer, first point, zeroWord test and first digit.
  let ready ← literalRange windows mask 5494
  unless read (slot .z) ready.state.stacks == signed 1 0 &&
      read (slot .base) ready.state.stacks == signed 1 1 &&
      read (slot .pw) ready.state.stacks == pack (Packed.block true (Reader.pairWidth 0 0-1)) do
    throw <| IO.userError "wrong first point"
  let hot := ready.prioritizeFile [slot .b,slot .c,slot .e,slot .f,slot .d,slot .g,slot .a]
  let probed ← scanProbes hot (Reader.pairWidth 0 0) 256 (Segment.recordBoundary 0) passes windows
  return probed.pause 256 2500000 atRecords

def reportFocus (offset : ℕ) (xs : List ℕ) : IO Unit := do
  IO.println s!"PairedFocus n 0 at {offset} words {csv xs}."

def sample19 {I : Input} (windows : Windows) (p : Observed I) : IO (Observed I) := do
  let r := p.observe 19
  unless r.2.length == 19 && r.1.state.acc.steps == p.state.acc.steps+19 do
    throw <| IO.userError s!"short observation at {p.state.acc.steps}"
  windows.modify fun ws => (p.state.acc.steps,r.1.state.acc.steps) :: ws
  reportFocus p.state.acc.steps r.2
  return r.1

/-- At test i, exactly i terms have been added. Check both unreduced
components before the instruction moves a cell from cnt to c2. -/
def checkTerm (s : Active) (w i time : ℕ) (d : ℤ) (table : Tape) : IO Unit := do
  let binom := if i > 48 then 0 else Nat.factorial 48 / (Nat.factorial i * Nat.factorial (48-i))
  let num := d * (1 - (if i % 2 == 0 then (binom : ℤ) else -(binom : ℤ)))
  unless pairedSite.right.right.right.left.left.atTest s.pc && s.acc.steps == time &&
      read (lag .c2) s.stacks == pack (Packed.block true i) &&
      read (lag .cnt) s.stacks == pack (Packed.block true (49-i)) &&
      read (lag .an) s.stacks == signed w num && read (lag .ad) s.stacks == signed w d &&
      read (lag .tab) s.stacks == table do
    throw <| IO.userError s!"affine partial sum {i} after {s.acc.steps} transitions"

/-- Look up the caller suffix backwards. Check each source, action
path, target and halt flag against the forward literal execution. -/
def checkTailViews {I : Input} (tail : Observed I) : IO Unit := do
  let r := tail.indexRest 256
  let xs := r.acc.reverse
  let directRun := direct pairedCode (fun ys x => x :: ys) 94 tail.state ([] : List PairedShot)
  unless r.pc.isNone && directRun.1.pc.isNone && r.stacks == directRun.1.stacks &&
      directRun.2.length == 94 && (findShot pairedCode xs 94).isNone do
    throw <| IO.userError "wrong indexed caller exit"
  let mut j := 94
  for y in directRun.2 do
    j := j-1
    let some x := findShot pairedCode xs j | throw <| IO.userError "missing caller step"
    unless x.source == y.source && x.result.2 == y.result.2 &&
        x.result.1.isNone == (j == 93) do
      throw <| IO.userError s!"wrong indexed caller step {j}"

/-- Use the remaining grouped execution as an online supplier. A
short stream must leave a live label and extending a good stream
past halt must reject. Test the first-error counter separately. -/
def tandemTail {I : Input} (tail : Observed I) (words : List ℕ) : IO Unit := do
  let p : Tandem I := ⟨tail.checkpoint,tail.checkpoint,rfl⟩
  let supply := drive pairedCode Segment.pairedMatch 256 (Tandem.consume (I := I) 128)
    (some p) tail.state.pc tail.state.stacks tail.valid.path.counts.finishes
  let some q := supply.acc | throw <| IO.userError "stream rejected the caller suffix"
  let single := fun (z : ℕ) => (⟨[(Span.one,z)],1⟩ : Tile)
  let some short := (words.dropLast.map single).foldl (Tandem.consume 128) (some p)
    | throw <| IO.userError "stream rejected a valid prefix"
  let policy := fun (i : ℕ) => (i-p.time)%11
  let want := fun (i : ℕ) => (words[i-p.time]?).getD 0
  let good := p.checkRest 128 policy want
  let post : Packet := (.literal,single 5)
  let empty : Packet := (.flat,⟨[],0⟩)
  let ys := strictSlice pairedCode Segment.pairedMatch 128 107 tail.state
  let some stop := ys.foldl (acceptPacket pairedCode Segment.pairedMatch) (some tail.state)
    | throw <| IO.userError "strict tail rejected"
  unless stop.pc.isNone && stop.acc.steps == q.time && Tandem.durationOf ys == 94 &&
      Tandem.sameWords ys (words.map fun z => (.literal,single z)) &&
      !(Tandem.sameWords ys (ys ++ [post])) &&
      (strictSlice pairedCode Segment.pairedMatch 128 1 stop).isEmpty do
    throw <| IO.userError "strict tail failed to clip at halt"
  let some atHalt := q.receive [empty] | throw <| IO.userError "rejected empty tile at halt"
  unless atHalt.pc.isNone && atHalt.acc.steps == q.time && (q.receive [empty,post]).isNone do
    throw <| IO.userError "packet retry crossed halt"
  unless words.length == 94 && supply.pc.isNone && q.lead.state.pc.isNone &&
      q.follow.state.pc.isNone && q.time == p.time+94 && short.time+1 == q.time &&
      short.lead.state.pc.isSome && (Tandem.consume 128 (some q) (single 5)).isNone &&
      good.1.time == q.time && good.2 == (q.time,true) &&
      decide (∀ k, read k supply.stacks = read k q.lead.state.stacks ∧
        read k supply.stacks = read k q.follow.state.stacks) do
    throw <| IO.userError "incorrect streaming stop"
  for j in [0,17,93] do
    let bad := p.checkRest 128 policy (fun i => if p.time+j ≤ i then want i+1 else want i)
    unless bad.1.time == q.time && bad.2 == (p.time+j,false) do
      throw <| IO.userError s!"incorrect first discrepancy at suffix index {j}"
  IO.println s!"PairedTandem tail {p.time} short {short.time} halt {q.time}."

/-- One contiguous run. Prices select observation positions. A jump
still executes the program, with no injected record, return or stack. -/
def paired : IO Unit := do
  let I := antichainInput 0
  let w := Reader.pairWidth 0 0
  let passes ← IO.mkRef ([] : List ColumnPass)
  let windows ← IO.mkRef ([] : Issued.Ranges)
  tandemWidth I
  let square ← squarePartition I
  let records ← throughSamples I passes windows
  let r := records.state
  let expected := Segment.packedRecords I
  unless r.pc.any (fun l => atRecords l r.stacks) && r.acc.steps == Segment.recordBoundary 0 &&
      r.acc.hits 29 == 49 &&
      decide (∀ k, read k r.stacks = pack (expected k)) do
    throw <| IO.userError s!"affine record boundary after {r.acc.steps} transitions"
  IO.println s!"Affine paired records 49 terms 0 steps {r.acc.steps}."
  reportActions 0 r.acc
  reportEvents r.acc records.rev.reverse 0
  let full := (← IO.getEnv "HASSE_AFFINE_FULL") == some "1"
  let table := pack (expected (lag .tab))
  let hot := records.prioritizeFile [lag .rhs,lag .aout,lag .saved,lag .result,
    lag .factor,lag .quo,lag .lhs]
  let setup ← sample19 windows hot
  let mut clock := r.acc.steps + Lagrange.lagSetupCost 49 w
  let mut p := setup.seek 1024 (clock - setup.state.acc.steps)
  let mut reported := records.rev.length
  let mut d : ℤ := 1
  checkTerm p.state w 0 clock d table
  for i in List.range (if full then 49 else 2) do
    let next ← sample19 windows p
    clock := clock + (Lagrange.outerStepTicks 49 w i + 1)
    let depth := if i < 2 then 1024 else 65536
    let probed ← scanProbes next w depth clock passes windows
    p := probed.seek depth (clock - probed.state.acc.steps)
    let factor := ((Nat.factorial i * Nat.factorial (48-i) : ℕ) : ℤ)
    d := d * (if i % 2 == 0 then factor else -factor)
    checkTerm p.state w (i+1) clock d table
    if i == 1 then
      IO.println s!"Affine paired records 49 terms 2 steps {p.state.acc.steps}."
      reportActions 2 p.state.acc
      reportEvents p.state.acc p.rev.reverse reported
      reportCoverage windows p 2 1024 square
      reported := p.rev.length
  if full then
    let cleanup ← sample19 windows p
    let tailPos := Segment.pairedMinimum - 94
    let probed ← scanProbes cleanup w 65536 tailPos passes windows
    let tail := probed.seek 65536 (tailPos - probed.state.acc.steps)
    unless tail.state.acc.steps == tailPos && tail.state.acc.hits 29 == 50 do
      throw <| IO.userError "missing last quotient or caller suffix"
    checkTailViews tail
    -- Request more than the expected suffix, then try once more at halt.
    -- Run the uncapped continuation from the same immutable checkpoint.
    let clipped := tail.observe 107
    unless clipped.2.length == 94 && clipped.1.state.pc.isNone &&
        (clipped.1.observe 1).2.isEmpty do
      throw <| IO.userError "literal window did not stop at the first halt"
    tandemTail tail clipped.2
    let some supplied := tail.feed clipped.2
      | throw <| IO.userError "word replay rejected the final 94 steps"
    unless supplied.state.pc.isNone && supplied.state.stacks == clipped.1.state.stacks &&
        supplied.state.acc.runs == clipped.1.state.acc.runs && supplied.rev == clipped.1.rev &&
        (tail.feed (clipped.2 ++ [5])).isNone && (tail.feed clipped.2.reverse).isNone do
      throw <| IO.userError "word replay disagreed at halt"
    let doneRun := tail.finish
    let u := doneRun.1
    let out : Bus → Tape := fun k => if k = .output then signed 1 1 else []
    unless u.acc.hits 29 == 50 && doneRun.2.1 == clipped.2 &&
        doneRun.2.2 == clipped.1.rev.reverse &&
        u.acc.bins.toList.all (fun b => selected b.1 == decide (b.2 < 100000)) &&
        u.acc.runs == clipped.1.state.acc.runs &&
        u.stacks == clipped.1.state.stacks && u.acc.steps == clipped.1.state.acc.steps &&
        u.pc.isNone && u.acc.steps == Segment.pairedMinimum &&
        decide (∀ k, read k u.stacks = out k) do
      throw <| IO.userError s!"affine continuation stopped after {u.acc.steps} transitions"
    windows.modify fun ws => (tailPos,u.acc.steps) :: ws
    reportLiteral tailPos doneRun.2.1
    reportFocus (tailPos+81) (doneRun.2.1.drop 81)
    reportEvents u.acc doneRun.2.2 reported
    reportActions 49 u.acc
    reportCoverage windows clipped.1 49 65536 square
    IO.println s!"AffineHalt n 0 count 1 steps {u.acc.steps}."
    -- The saved pass positions constrain only the observer. A fresh
    -- producer and a separate packet reader start at the delimiter.
    let ps := (← passes.get).reverse
    unless ps.length == 4999 do
      throw <| IO.userError "wrong number of column passes"
    let plan ← columnPlan ps w u.acc.steps
    let a := 98*w*w
    let b := 4951*w*w
    let sizes := [a,a,b,b]
    let ((producer,consumer),survey,rest) :=
      orderedSurvey I 65536 transferTag (surveyRequests w sizes) plan
    let some checked := consumer | throw <| IO.userError "rejected a paired packet"
    unless producer.pc.isNone && checked.pc.isNone && producer.stacks == checked.stacks &&
        decide (∀ k, read k checked.stacks = out k) &&
        producer.acc.steps == u.acc.steps && checked.acc.steps == u.acc.steps &&
        checked.acc.runs == u.acc.runs && producer.acc.runs == checked.acc.runs &&
        u.acc.bins.toList.all (fun b => checked.acc.hits b.1 == b.2) &&
        checked.acc.bins.toList.all (fun b => u.acc.hits b.1 == b.2) do
      throw <| IO.userError "guided reader disagreed with the checkpointed run"
    IO.println s!"GuidedHalt n 0 count 1 steps {checked.acc.steps} runs {checked.acc.runs.count}."
    let report ← surveyReport survey u.acc.steps w sizes
    IO.println s!"PairedSurvey n 0 {report}"
    unless rest == some [] do
      throw <| IO.userError "addressed transfer sequence disagrees with the pass schedule"
    reportOrder ps w u.acc.steps

def run : IO Unit := do
  let ranges := Issued.includeEvents [(5,9),(2,2),(0,3),(6,8),(1,4)] [(2,9),(9,7)]
  unless Issued.count 10 ranges == some 9 && Issued.count 9 ranges == none &&
      Issued.count 10 ((4,5) :: ranges) == some 10 && Issued.count 10 [(3,2)] == none do
    throw <| IO.userError "invalid coverage of overlapping observations"
  streamIntervals
  for n in List.range 6 do
    strictWidth n
  checkFronts
  checkRows
  for w in [1,31,32,33,80,127,128,129] do
    checkMasks w
  for w in [80,127,Reader.pairWidth 0 0] do
    for (x,y) in ([(-1,1),(-3,-5),(49,-48)] : List (ℤ × ℤ)) do
      arithmetic mulPass.prog (.inl (.run .start)) (.inl .clean) false w x y
    arithmetic divPass.prog (.inl (.run false false .start)) (.inl (.dropR false false))
      true w 1 1
  paired

end AffineChecks

def compareSegments : IO Unit := do
  checkSingleSteps
  checkRecordWindows
  checkProjection
  checkWitnesses
  checkEntries
  checkDrains
  checkEdgeInspections
  checkEdgeTails
  checkPackedTails
  checkDetPrices
  checkEdgeSelections
  checkEdgePivots
  let accepted := (List.range 49).filter fun j => decide ((Odometer.tuple 6 2 j).sum ≤ 6)
  let supported := accepted.filter fun j =>
    SystemTables.supportBit 6 (r := 2) (fun _ => 1) j != 0
  unless accepted.length * 6 == 168 && SystemTables.order 6 2 == 168 &&
      supported.length * 6 == 24 do
    throw <| IO.userError "one-edge system order or numerator support"
  for (m, ticks) in [(0,4810), (1,9323), (2,18074), (3,34024)] do
    let I := oneEdge m
    unless Loop.indices I == [1] && Segment.outsideTicks I == ticks do
      throw <| IO.userError s!"one-edge outside clock mismatch on {I.n} labels"
    unless Loop.roundCensus I 1 == ([1,1,m+1] ++ List.replicate 8 0) do
      throw <| IO.userError s!"one-edge census mismatch on {I.n} labels"
    let W := Reader.pairWidth 2 I.n
    let base := Segment.unitRoot 2 I.n ([1,1,1] ++ List.replicate 8 0)
    unless base == 5688*W^2 + 206049*W + 839536 do
      throw <| IO.userError s!"one-edge unit price mismatch on {I.n} labels"
    IO.println s!"EdgeUnit n {I.n} width {W} ticks {base}."
  segments "isolated" (twoChains 2 1) 3 11 2423
  segments "reverse" reverseIsolated 3 11 2423
  segments "chain" (chain 3) 1 11 2423
  segments "twins" twins 12 11 2426
  segments "divisors" (divisors 5) 12 51 7806
  segments "three-two" (twoChains 3 2) 10 102 7807
  segments "three-three" (twoChains 3 3) 20 102 7809
  IO.println "Matched twelve intermediate returns to the next call in both controllers."
  IO.println "Matched seven final returns in both controllers with short, exact and spare fuel."
  unless seekBoundary do
    throw <| IO.userError "failed first-call search boundary"
  IO.println "Matched all seven cutoff pairs and the first call with zero and spare fuel."
  unless rejectCuts do
    throw <| IO.userError "segmented replay accepted an invalid witness"
  IO.println "Rejected nine altered segment witnesses."
  unless searchBoundary do
    throw <| IO.userError "segment search boundary or canonical accumulator"
  IO.println "Matched both search budgets and rejected the accumulator alias at width eleven."

/-- Locate the first Lagrange test. Its first transition writes qw,
which stays live throughout setup. Re-enter the final block one step
at a time so the caller can inspect the records before the first copy. -/
def seekLagrange {L : Type} (program : Program Bus L) (atEntry : Option L → Bool)
    (fuel : ℕ) (pc : L) (cells : Replay.Cells Bus) :
    IO (ℕ × Option L × Replay.Cells Bus) := do
  let mut state := (some pc, cells)
  let mut spent := 0
  for _ in [0:fuel / 128] do
    let r := Replay.run program 128 state.1 state.2
    if !(Replay.store r.2.2 (lag .qw)).isEmpty then break
    unless r.2.1.isSome do throw <| IO.userError "halt before Lagrange"
    state := r.2
    spent := spent + 128
  for _ in [0:128] do
    if atEntry state.1 then break
    state := (Replay.run program 1 state.1 state.2).2
    spent := spent + 1
  unless atEntry state.1 && decide (spent ≤ fuel) do
    throw <| IO.userError "missed the first Lagrange test"
  return (spent, state)

/-- One proper core through halt. Replace just the grid and width builders.
The first point fails the mask. Four points remain for a cubic. Keep the
recursive sample solver, Lagrange flow and both dispatch tests. -/
def shortProper : IO Unit := do
  let I := twoChains 2 1
  let nums := [2,3,4,5].map fun t => (directValue I 1 t).num
  unless nums == [13427681,44924100,106020799,206526698] do
    throw <| IO.userError "proper-core sample numerators"
  let small := Flow.seq (pushWord (slot .grid) (unary 5))
    (.seq (pushWord (slot .mask) (Reader.bits (fun i => decide (0 < i)) 5))
      (.seq (pushWord (slot .pw) (unary 40)) (pairedReconstruction .nop)))
  let stage := Flow.test (Odometer.emptyCode (loop .size)) unitCoefficient
    (ifFull unitCoefficient small)
  let program := framed (controllerEntry stage) (controllerWith stage).body
  let fuel := 500000000
  let reconstruction := (controllerSite stage).no.right.no.right.right.right
  let entry := reconstruction.right.left.left.left
  let (spent, pc, cells) ← seekLagrange program entry.atTest fuel .header
    (Replay.initial Private (encodeInput I))
  let s := Replay.store cells
  let records := cellWords 40 [2,13427681,3,44924100,4,106020799,5,206526698]
  unless s (lag .cnt) == unary 4 && s (lag .tab) == records &&
      s (lag .den) == enc 40 1 && s (lag .pw) == unary 40 do
    throw <| IO.userError "short proper core emitted the wrong records"
  let ticks := Lagrange.positiveTicks 4 40 11
  let short := Replay.run program (ticks-1) pc cells
  let expected := Segment.afterCall I ⟨2154,1,0⟩
  -- The last empty-stack test leaves the store unchanged. Only the
  -- program counter distinguishes the two sides of this transition.
  unless short.1 == 0 && (short.2.1.bind reconstruction.right.read).isSome &&
      decide (∀ x, Replay.store short.2.2 x = expected x) do
    throw <| IO.userError "premature reconstruction return"
  let back := Replay.run program 1 short.2.1 short.2.2
  unless back.1 == 0 && back.2.1.isSome && (back.2.1.bind reconstruction.right.read).isNone &&
      decide (∀ x, Replay.store back.2.2 x = expected x) do
    throw <| IO.userError "short proper core failed the Lagrange clock or return store"
  let r := Replay.run program 2656 back.2.1 back.2.2
  let used := spent + ticks + 2656
  unless r.1 == 0 && Replay.accepts r (encodeCount 3) && decide (used ≤ fuel) do
    throw <| IO.userError s!"short proper core failed within {fuel} transitions"
  IO.println s!"Short records ready at {spent}, Lagrange {ticks}, suffix 2656."
  -- Controller prefix, dispatch, three supplied words, five empty cleanup loops.
  let fixed := 2154 + 11 + (5+5+40) + 5 + sweepCharge 5 40 4 14
  let setup := 4 * Segment.rootCharge 2 3 40 + 14
  unless decide (fixed + setup < spent) do throw <| IO.userError "missing short point solves"
  IO.println s!"Short point solves by subtraction {spent-fixed}."
  IO.println s!"Short recursive calls by subtraction {spent-fixed-setup}."
  IO.println s!"Short proper returned 3 in {used} of {fuel} transitions."

/-- Exercise the standalone clock at zero, on a two-step flow,
one step short and with unused fuel. Its private halt is free. -/
def flowBoundary : Bool :=
  let v : Replay.Cells Bus := [(.source, [true])]
  let out : Bus := .work .out
  let f : Flow Bus := .seq (put out true) (put out false)
  let complete (r : ℕ × Store Bus) :=
    r.1 == 2 && decide (∀ x, r.2 x = Function.update (Replay.store v) out [false,true] x)
  (Replay.flowTrial .nop v 0).any (fun r =>
    r.1 == 0 && decide (∀ x, r.2 x = Replay.store v x)) &&
    (Replay.flowTrial f v 1).isNone && (Replay.flowTrial f v 2).any complete &&
    (Replay.flowTrial f v 11).any complete

/-- At the exact exit, the next instruction belongs to the caller.
One further standalone step must invalidate the checkpoint. -/
def resumeBoundary : Bool :=
  let first : Flow Bus := put .value true
  let body := Flow.seq first (put .value false)
  let site := (Site.body body (Sum.inl ())).left
  let run (elapsed : ℕ) := Replay.resume site (Replay.checkpoint first [] elapsed)
  let done (extra : ℕ) := fun (r : ℕ × Option (Label body.Lbl) × Store Bus) =>
    r.1 == extra && r.2.1.isNone && decide (∀ k : Bus, r.2.2 k = slots [] [] [] [true] k)
  (run 0 5).any (done 0) && (run 1 4).any (done 0) && (run 1 11).any (done 7) &&
    (run 1 3).any (fun r => r.1 == 0 && r.2.1.isSome) && (run 2 11).isNone

/-- A later visit starts with a nonzero subtotal. Compare its resumed
store with direct local replay initialized from the expected tuple. -/
def laterCheckpoint : Bool :=
  let I := divisors 5
  let v := Segment.callCells I ⟨0,99,8⟩
  let ref := Replay.checkpoint pairedInterpolation v 1024
  let same {L : Type} (r : ℕ × Option (Label L) × Store Bus) :=
    r.1 == 0 && r.2.1.isSome && r.2.2 (.work .acc) == enc 27 8 &&
      decide (∀ k, r.2.2 k = Replay.store ref.2.2 k)
  ref.2.1.isSome && (Segment.resumeNth pairedSite I 2 255 769).any same &&
    (Segment.resumeNth adaptiveSite I 2 255 769).any same

/-- A single edge and an isolated label leave three possible gaps
for the outsider. The new tests cost 1 + (3*2+3) + 1 transitions.
Both programs should be inside the original grid power builder. -/
def partialPrefix : Bool :=
  let I := twoChains 2 1
  let start := Replay.initial Private (encodeInput I)
  let a := Replay.run adaptiveCode 50000 (some .header) start
  let b := Replay.run pairedCode 49989 (some .header) start
  let v := Segment.callCells I ⟨0, 1, 0⟩
  let c := Replay.run (Replay.standalone pairedInterpolation) (49989-2154)
    (some (pairedInterpolation.entry some none)) v
  let s := Replay.store a.2.2
  a.1 == 0 && b.1 == 0 && a.2.1.isSome && b.2.1.isSome &&
    s (loop .size) == unary 2 && s (loop .width) == unary 3 &&
    s (layout .R) == unary 11 && s (layout .Y) == unary 6 &&
    s (loop .census) == ulist ([1,1,1] ++ List.replicate 8 0) &&
    s (.work .wd) == unary 11 && s (.work .acc) == enc 11 0 &&
    decide (∀ i, s i = Replay.store b.2.2 i) && c.1 == 0 && c.2.1.isSome &&
    decide (∀ i, s i = Replay.store c.2.2 i) &&
    (Replay.flowTrial pairedInterpolation v (49989-2154)).isNone &&
    (Segment.resumeNth pairedSite I 0 112 47723).any (fun r =>
      r.1 == 0 && r.2.1.isSome && decide (∀ k, r.2.2 k = s k)) &&
    (Segment.resumeNth adaptiveSite I 0 112 47723).any (fun r =>
      r.1 == 0 && r.2.1.isSome && decide (∀ k, r.2.2 k = s k)) &&
    (Segment.resumeNth pairedSite I 1 0 0).isNone

/-- Start the original controller on the one-bit encoding of the
empty poset. Run past the real grid and scale builders, stopping in
the unary square of 66283 before the cubic width is allocated. -/
def pairedWidthPrefix : Bool :=
  let r := Replay.run pairedCode 1700000 (some .header) (Replay.initial Private [false])
  let s := Replay.store r.2.2
  r.1 == 0 && r.2.1.isSome && s (slot .grid) == unary 49 && s (slot .mask) == unary 49 &&
    s (slot .base) == unary 66283 && s (slot .a) == unary 1 &&
    (s (slot .b)).length + (s (slot .save)).length == 66283 &&
    (s (slot .c)).length + (s (slot .tmp)).length == 66283 &&
    !(s (slot .d)).isEmpty && s (slot .pw) == [] &&
    s (loop .census) == ulist [0] && s (.work .wd) == unary 2 && s (.work .acc) == enc 2 0

/-- No inactive digits and no population rows. -/
def scalarCell : Bool :=
  let s := initial [(.pw,unary 6),(.z,enc 6 1),(.work 4,ulist [1,1]),(.work 10,unary 2),
    (.work 19,ulist [1,0]),(.work 25,cellWords 6 [1,1,-2]),(.work 34,unary 1)]
  let cost := SystemTables.measureCost 2 0 + SystemTables.populateCost 2 (pairedCost 5 0 2 0 2 2)
  check (SystemTables.produce SystemTables.pairedFlow) cost s
    (SystemTables.prepared s 2 5 (tableOf [[1,0],[0,1]]) (tableOf [[1,5],[0,7]]))

end Positive

/-- Order words on `m` core positions: increasing, decreasing, rotated, and odd
positions before even ones. On two chains the words give different censuses. -/
def censusWords (m : ℕ) : List (List ℕ) :=
  [List.range m,(List.range m).reverse,(List.range m).rotate 1,
    (List.range m).filter (· % 2 == 1) ++ (List.range m).filter (· % 2 == 0)]

#eval show IO Unit from do
  unless (List.range 10).all (fun n => countBits (antichain n) == encodeCount n.factorial) do
    throw <| IO.userError "antichain count"
  unless two true == 6 && two false == 0 do
    throw <| IO.userError "singular matrices"
  unless (List.range 8).all (fun n =>
      (core (chain n)).length == n/2*2 && (candidates (chain n)).card == 1) do
    throw <| IO.userError "chain cover or ordering"
  unless (List.range 64).all (fun i => (List.range 64).all (arithmetic i)) do
    throw <| IO.userError "six-bit arithmetic"
  unless (List.range 8).all (fun n =>
      (List.finRange n).all (fun i => (List.finRange n).all (testQuery n i))) do
    throw <| IO.userError "matrix access"
  unless testDivision (-63) (-7) 9 && testDivision 64 1 64 && testDivision 0 (-64) 0 do
    throw <| IO.userError "signed normalization"
  let small := (List.range 32).map fun i => (i : ℤ) - 16
  unless small.all (fun x => small.all (testSigned x)) do
    throw <| IO.userError "two's complement routines"
  unless small.all (fun q => (small.filter (· ≠ 0)).all (testExact q)) do
    throw <| IO.userError "exact signed division"
  unless testRecords do
    throw <| IO.userError "record table"
  unless (List.range 4).all (fun r => (List.range 4).all (testOffsets r)) do
    throw <| IO.userError "offset sweep"
  unless (List.range 5).all (fun h => testOrders h (put 11 false) h.factorial &&
      testOrders h (cmpFlow 7 8 14 15 11 (· == .lt)) 1) do
    throw <| IO.userError "order sweep"
  unless testCoreSweep (chain 0) 1 && testCoreSweep (chain 3) 1 && testCoreSweep (chain 4) 1 &&
      testCoreSweep (twoChains 2 2) 6 do
    throw <| IO.userError "core sweep"
  unless [chain 0,chain 3,chain 5,twoChains 2 3,twoChains 3 3].all (fun I =>
      (censusWords (Exec.core I).length).all (testCensus I)) do
    throw <| IO.userError "census flow"
  unless [chain 0,chain 3,chain 5,twoChains 2 3,divisors 6].all testCover do
    throw <| IO.userError "cover flow"
  unless [chain 0,chain 3,twoChains 1 2,twoChains 2 2,divisors 4].all testOrderStage do
    throw <| IO.userError "order stage"
  unless small.all (fun x => [-16,-5,0,7,15].all (testWordFlows 8 x)) do
    throw <| IO.userError "word flows"
  unless (List.range 20).all testNatWord do
    throw <| IO.userError "unary to word"
  unless [[],[0],[1,0],[3,2,0,1],[5],[4,4]].all (fun l =>
      testFactorials l 1 && testFactorials l (-3)) do
    throw <| IO.userError "factorial flows"
  unless small.all (fun q => (small.filter (· ≠ 0)).all (testDivFlow q)) do
    throw <| IO.userError "division flow"
  unless (List.range 4).all (fun i => (List.range 4).all (testTableFlow i)) do
    throw <| IO.userError "record flows"
  unless testDetFlow 7 [[3]] && testDetFlow 7 [[1,2],[3,4]] &&
      testDetFlow 7 [[2,0,1],[1,3,2],[1,1,1]] && testDetFlow 3 [[2,0,1],[1,3,2],[1,1,5]] &&
      testDetFlow 9 [[0,1,2],[3,-1,4],[2,2,-3]] &&
      testDetFlow 9 [[1,2,0,1],[0,1,3,-1],[2,0,1,1],[1,1,1,2]] do
    throw <| IO.userError "determinant flow"
  unless testMinors 6 1 [[1],[2]] && testMinors 6 1 [[1],[1]] && testMinors 6 1 [[0],[2]] &&
      testMinors 6 2 [[1,1],[2,4],[3,9]] && testMinors 6 2 [[1,1],[2,4],[3,6]] do
    throw <| IO.userError "minor sweep"
  unless (List.range 6).all (fun j =>
      let d := j+1
      let p : ℕ → ℤ := fun k => if k = 0 then -1 else if k = d then 2 else 0
      let row := Minor.Packing.rowAt d p 32 4 2 0
      let xs := (List.range 16).map fun i => 2*(i+2)^d-1
      Minor.Packing.countBlocks d 4 row == (xs.map Minor.ones).sum &&
        xs.all (fun x => Minor.inspection 32 (-(x : ℤ)) == Minor.compactInspection 32 (-(x : ℤ)))) do
    throw <| IO.userError "packed polynomial grid inspections"
  unless testGrid 6 1 4 [[1],[-2]] [[1],[1]] rfl && testGrid 6 1 3 [[0],[0]] [[1],[2]] rfl do
    throw <| IO.userError "grid filter"
  unless testTables 0 4 && testTables 1 8 && testTables 2 8 && testGridMask 2 6 3 &&
      testGridMask 3 6 4 && (List.range 4).all (testSizes 0) do
    throw <| IO.userError "grid tables"
  IO.println "Passed counting, interpolation, cover, arithmetic and matrix access checks."
  IO.println "Passed signed word, exact division and record table controller checks."
  IO.println "Passed offset sweep, order sweep and core table oracle flow checks."
  IO.println "Passed census flow checks."
  IO.println "Passed greedy cover and order setup flow checks."
  IO.println "Passed order stage checks with the census as the loop body."
  IO.println "Passed word arithmetic and factorial product flow checks."
  IO.println "Passed exact division and record table flow checks."
  IO.println "Passed determinant, minor sweep and grid filter flow checks."
  unless [chain 0,chain 1,chain 3,chain 4].all testController do
    throw <| IO.userError "controller"
  IO.println "Passed grid table layout and grid size checks."
  IO.println "Passed controller checks with a consumer adding one per core order."
  unless [chain 0,chain 1,chain 3,chain 4].all (fun I => testConsumer I 1) &&
      (List.range 6).all (fun n => testConsumer (antichainInput n) n.factorial) do
    throw <| IO.userError "consumer"
  IO.println "Passed consumer checks with a stage pushing the word of one, on chains and antichains."
  unless (List.range 6).all testInterpWidth do
    throw <| IO.userError "interpolation width flow"
  IO.println "Passed the bit length flow of the interpolation stage."
  unless [antichainInput 0, antichainInput 1].all testGridRound do
    throw <| IO.userError "grid stage in a round"
  IO.println "Passed the grid stage in the store of a round, for the empty core order over zero and one labels."
  let pairVals : List ℤ := [-3,0,2]
  let pairCases : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
    pairVals.flatMap fun x => pairVals.flatMap fun y => pairVals.flatMap fun z =>
      pairVals.flatMap fun v => [-5,3].flatMap fun k => [(x,y,z,v,k)]
  unless pairCases.all (fun c => testPairs 8 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) do
    throw <| IO.userError "pairs layer"
  IO.println "Passed the unreduced pairs layer: multiply, add, negate, scale, move and copy at their exact costs."
  unless testLagrange 2 24 8 (fun i => [1,2][i]!) (fun i => ([3,5][i]! : ℤ)) 1 1 &&
      testLagrange 3 44 8 (fun i => [1,2,3][i]!) (fun i => ([3,-5,2][i]! : ℤ)) 2 13 &&
      testLagrange 3 24 8 (fun i => [5,1,3][i]!) (fun i => ([-2,2,0][i]! : ℤ)) 1 3 &&
      testLagrange 1 16 8 (fun _ => 1) (fun _ => 7) 1 7 &&
      testLagrange 2 16 8 (· + 1) (fun _ => 0) 1 0 do
    throw <| IO.userError "Lagrange stage"
  IO.println "Matched the exact Lagrange clocks for one to three pairs, including zero over a negative denominator."
  unless (List.range 7).all (fun G => (List.range (2^G)).all fun x =>
      testReader G (fun j => x.testBit j)) do
    throw <| IO.userError "point reader"
  IO.println "Passed the point reader on every bit pattern of up to six grid points."

  unless Positive.dot 0 0 2 [2,1] [3,-4] (-8) &&
      Positive.dot 1 1 3 [1,1,2,1] [-2,4,1,-1] 51 &&
      Positive.dot 2 0 5 [1,2,1,3,1,4] [0,0,0,0,0,0] 0 &&
      Positive.dot 2 10 5 [4,1,3,1,2,1] [0,0,0,0,0,0] 0 do
    throw <| IO.userError "active dot product"
  unless Positive.shiftedDot do
    throw <| IO.userError "nonzero offset with partial tables"
  unless Positive.traversal do
    throw <| IO.userError "paired table traversal"
  unless Positive.determinants do
    throw <| IO.userError "scaled Cramer operands"
  IO.println "Passed the active dot product, paired table traversal and scaled determinant checks."
  unless (List.range 6).all (fun w => (List.range (2^(w+1))).all
      fun j => Positive.routeClock w ((j : ℤ) - 2^w)) do
    throw <| IO.userError "signed coordinate route or rewind"
  unless Positive.replacePrefix && (List.range 31).all Positive.levelCount do
    throw <| IO.userError "replacement prefix or suspended level counter"
  unless [8,9,10].all Positive.selected do
    throw <| IO.userError "target column selection"
  unless Positive.indices 2 0 2 1 0 [] [] 1 0 &&
      Positive.indices 1 2 3 1 2 [1,0] [0,0] 0 2 &&
      Positive.indices 2 2 12 10 11 [0,2] [0,1] 0 3 &&
      Positive.indices 2 2 12 9 5 [1,1] [1,0] 1 1 do
    throw <| IO.userError "decoding system offsets and tags"
  unless Positive.indexedSum do
    throw <| IO.userError "decoded population sum and tuple restoration"
  unless Positive.bumpIndex do
    throw <| IO.userError "incrementing a decoded row digit"
  IO.println "Passed the bank, level, replacement, index and population sum checks."

  unless Positive.pairedRecord 3 5 1 1 && Positive.pairedRecord 3 1 (-6) (-6) &&
      Positive.pairedRecord 3 2 18 18 && Positive.pairedRecord 3 9 0 0 &&
      Positive.pairedRecord 9 4 0 435 && Positive.pairedRecord 9 5 (-13) 774 &&
      Positive.pairedRecord 9 6 0 (-1596) && Positive.pairedRecord 9 7 39 1995 do
    throw <| IO.userError "paired CE and PC entries, replacement and restoration"
  unless Positive.tableClock 3 2 [[-17]] [[16]] &&
      Positive.tableClock 5 0 [[1,-2],[3,1]] [[2,1],[1,-2]] &&
      Positive.tableClock 5 1 [[-9,2],[0,3]] [[-4,1],[8,2]] &&
      Positive.tableClock 3 3 [[19,0,1],[1,3,2],[1,1,1]] [[0,-3,1],[2,7,1],[1,1,-5]] do
    throw <| IO.userError "determinants, table decoding or quotient signs"
  unless Positive.scalarCell && Positive.solvedCell do
    throw <| IO.userError "paired traversal or successor quotient"
  unless (List.range 4).all (fun M => (List.range 4).all (Positive.offsetClock M)) &&
      ([-3,0,3] : List ℤ).all (fun q => [2,-2].all (Positive.signedCell q)) do
    throw <| IO.userError "variable offset timing or signed quotient timing"
  unless Positive.finishedFrame 0 24 4851 && Positive.finishedFrame 1 96 55759 &&
      Positive.finishedFrame 2 320 107143 do
    throw <| IO.userError "positive frame, quotient or restoration of older banks"
  IO.println "Matched sixteen offset clocks, six signed quotients and three positive frame clocks."
  unless Positive.recursiveFrame [] 1 45 && Positive.recursiveFrame [-1,1] 0 252 &&
      Positive.recursiveFrame [0,1] 4 5135 && Positive.recursiveFrame [2,0] 12 59878 &&
      Positive.recursiveFrame [1,1,1] 192 64833 && Positive.recursiveFrame [3,1] 320 120495 &&
      Positive.recursiveFrame [1,-1] 0 8804 && Positive.recursiveFrame [2,2] 480 92767 do
    throw <| IO.userError "recursive clock, bank construction or return"
  IO.println "Matched eight recursive cutoffs to direct runs with suspended records."
  unless Positive.emptyCoreSweep && Positive.chainSweep do
    throw <| IO.userError "mask, sample sweep or interpolation of the emitted records"
  IO.println "Matched six point clocks to the two sweeps through interpolation."
  unless Positive.wiredAntichain 0 && Positive.wiredAntichain 3 do
    throw <| IO.userError "mounted sample sweep, interpolation or preservation of outer stacks"
  IO.println "Passed the mounted sweep and interpolation on zero and three labels."
  unless [antichainInput 0, antichainInput 3, chain 2].all Positive.productionStart &&
      (List.range 7).all (fun w => (List.range (2^w)).all (Positive.productionEnd w)) do
    throw <| IO.userError "production entry, accumulator preparation, trim or halt"
  unless Positive.shortAntichain 0 && Positive.shortAntichain 3 do
    throw <| IO.userError "short-grid controller from the encoded input through halt"
  IO.println "Passed production entry and readout, and two short-grid controller runs."

  for n in List.range 6 do
    Positive.fullAntichain n
  Positive.fullCore "edge" (chain 2) 1
  Positive.fullCore "reverse" Positive.reverseEdge 1
  Positive.fullCore "matching" (twoChains 2 2) 6
  unless Positive.flowBoundary do
    throw <| IO.userError "standalone exit clock"
  IO.println "Matched the standalone flow clock with zero, short, exact and spare fuel."
  unless Positive.resumeBoundary && Positive.laterCheckpoint do
    throw <| IO.userError "checkpoint exit or relocation of a later call"
  IO.println "Resumed through a caller halt and matched the third divisibility call at step 1024."
  unless Positive.partialPrefix do
    throw <| IO.userError "proper nonempty core failed to enter the production grid builder"
  IO.println "Passed the proper-core prefix comparison at the eleven-transition offset."

  unless Positive.pairedWidthPrefix do
    throw <| IO.userError "original grid, mask, scale or unary width preparation"
  IO.println "Passed the original 49-point grid and reached the unary square of 66283."

  for n in List.range 6 do
    Positive.convolution s!"antichain {n}" (antichainInput n) n.factorial
  Positive.convolution "edge" (chain 2) 1
  Positive.convolution "isolated" (twoChains 2 1) 3
  Positive.convolution "chain" (chain 3) 1
  Positive.convolution "twins" Positive.twins 12
  Positive.compareSegments
  Positive.reconstructionClocks
  Positive.antichainClocks
  Positive.gridClocks

-- Keep both long simulations separate so earlier output survives a failure.
#eval Positive.AffineChecks.run
#eval Positive.shortProper

end HasseCoverChecks
