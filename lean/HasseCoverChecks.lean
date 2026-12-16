import HasseDecode
import HasseMatrixAccess
import HasseReadoutTime

/-! Executable regression checks for the two standalone report trees.
Run after building the modules listed in VERIFY-187.md. -/
namespace HasseCoverChecks
open HasseCounting HasseCounting.Exec HasseCounting.Stack CoMoMRecursiveEvaluator
open HasseVertexCoverFPT CoMoMGenericMinors

def antichain (n : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++ List.replicate (n*n) false

def two (b : Bool) := recover
    (fun (_ : Fin 2) (_ : Alphabet 2) => if b then 1 else 0)
    (integerMatrix (fun k => k.val) (exponent 2)) 2 (fun _ => 1)

def chain (n : ℕ) : Input where
  n := n
  ltTable i j := decide (i < j)
  irrefl i := by simp
  trans := by simp only [decide_eq_true_eq]; exact fun h k => lt_trans h k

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
  IO.println "Passed counting, interpolation, cover, arithmetic and matrix access checks."

end HasseCoverChecks
