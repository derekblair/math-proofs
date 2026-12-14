import Init
import Data

namespace ImageNine
set_option maxRecDepth 20000
set_option maxHeartbeats 0

inductive Kind where | cyc | elm
deriving DecidableEq

def bound : Kind → Nat | .cyc => 9 | .elm => 81
def neg : Kind → Nat | .cyc => 8 | .elm => 56

def atPoint (k : Kind) (m a : Nat) : Nat :=
  match k with
  | .cyc => m*a % 9
  | .elm =>
    let a0 := a/3
    let a1 := a%3
    let m0 := m/27
    let m1 := m/9%3
    let m2 := m/3%3
    let m3 := m%3
    ((m0*a0+m1*a1)%3)*3+((m2*a0+m3*a1)%3)

def invertible (k : Kind) (m : Nat) : Bool :=
  m < bound k && (List.range 9 |>.map (atPoint k m)).eraseDups.length == 9

def intertwine (k : Kind) (c m n : Nat) : Bool :=
  (List.range 9).all fun a => atPoint k c (atPoint k m a) == atPoint k n (atPoint k c a)

def rows : Kind → List (Nat × List (Nat × Nat))
  | .cyc => cycRows | .elm => elmRows

def acts : Kind → List (Nat × Nat)
  | .cyc => cycActs | .elm => elmActs

abbrev PairTable := List (Nat × Nat × Nat)

def tables : Kind → List PairTable
  | .cyc => [cycPair0,cycPair1,cycPair2,cycPair3,cycPair4]
  | .elm => [elmPair0,elmPair1,elmPair2,elmPair3,elmPair4,elmPair5,elmPair6]

def canonicalAction (k : Kind) (m n : Nat) : Bool :=
  (List.range (bound k)).all fun u =>
    ! (u < n && (List.range (bound k)).any fun c =>
        invertible k c && intertwine k c m u)

def actionCheck (k : Kind) (m : Nat) : Bool :=
  let (n,c) := (acts k)[m]?.getD (0,0)
  !(invertible k m && m != neg k) ||
  ((rows k).any (fun r => r.1 == n) &&
    invertible k c && intertwine k c m n)

def pairLess (x y u v : Nat) : Bool := x < u || (x == u && y < v)

def canonicalPair (k : Kind) (m a b : Nat) : Bool :=
  (List.range (bound k)).all fun c =>
    ! (invertible k c && intertwine k c m m &&
      pairLess (atPoint k c a) (atPoint k c b) a b)

def pairCheck (k : Kind) (m : Nat) (reps : List (Nat × Nat))
    (T : PairTable) (a b : Nat) : Bool :=
  let (x,y,c) := T[a*9+b]?.getD (0,0,0)
  a == b ||
  (reps.contains (x,y) && invertible k c && intertwine k c m m &&
    atPoint k c a == x && atPoint k c b == y)

def rowCheck (k : Kind) (r : Nat × List (Nat × Nat)) (T : PairTable) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => pairCheck k r.1 r.2 T a b

theorem cycActionsOK : (List.range 9).all (actionCheck .cyc) = true := by decide
theorem elmActionsOK : (List.range 81).all (actionCheck .elm) = true := by decide

theorem rcy0 : rowCheck .cyc (cycRows[0]!) cycPair0 = true := by decide
theorem rcy1 : rowCheck .cyc (cycRows[1]!) cycPair1 = true := by decide
theorem rcy2 : rowCheck .cyc (cycRows[2]!) cycPair2 = true := by decide
theorem rcy3 : rowCheck .cyc (cycRows[3]!) cycPair3 = true := by decide
theorem rcy4 : rowCheck .cyc (cycRows[4]!) cycPair4 = true := by decide
theorem rel0 : rowCheck .elm (elmRows[0]!) elmPair0 = true := by decide
theorem rel1 : rowCheck .elm (elmRows[1]!) elmPair1 = true := by decide
theorem rel2 : rowCheck .elm (elmRows[2]!) elmPair2 = true := by decide
theorem rel3 : rowCheck .elm (elmRows[3]!) elmPair3 = true := by decide
theorem rel4 : rowCheck .elm (elmRows[4]!) elmPair4 = true := by decide
theorem rel5 : rowCheck .elm (elmRows[5]!) elmPair5 = true := by decide
theorem rel6 : rowCheck .elm (elmRows[6]!) elmPair6 = true := by decide

theorem rowChecks (k : Kind) :
    ((rows k).zip (tables k)).all (fun (r,T) => rowCheck k r T) = true := by
  cases k
  · change (rowCheck .cyc (cycRows[0]!) cycPair0 &&
       (rowCheck .cyc (cycRows[1]!) cycPair1 &&
       (rowCheck .cyc (cycRows[2]!) cycPair2 &&
       (rowCheck .cyc (cycRows[3]!) cycPair3 &&
        rowCheck .cyc (cycRows[4]!) cycPair4)))) = true
    rw [rcy0, rcy1, rcy2, rcy3, rcy4]; rfl
  · change (rowCheck .elm (elmRows[0]!) elmPair0 &&
       (rowCheck .elm (elmRows[1]!) elmPair1 &&
       (rowCheck .elm (elmRows[2]!) elmPair2 &&
       (rowCheck .elm (elmRows[3]!) elmPair3 &&
       (rowCheck .elm (elmRows[4]!) elmPair4 &&
       (rowCheck .elm (elmRows[5]!) elmPair5 &&
        rowCheck .elm (elmRows[6]!) elmPair6)))))) = true
    rw [rel0, rel1, rel2, rel3, rel4, rel5, rel6]; rfl

def allReps (k : Kind) := (rows k).flatMap fun r => r.2.map (fun ij => (r.1,ij))

theorem orbitCountCyc : (allReps .cyc).length = 70 := by decide
theorem orbitCountElm : (allReps .elm).length = 80 := by decide
theorem noDuplicateCodes (k : Kind) : (allReps k).eraseDups = allReps k := by
  cases k <;> decide

theorem actionCountCyc : ((List.range 9).filter (invertible .cyc)).length = 6 := by decide
theorem actionCountElm : ((List.range 81).filter (invertible .elm)).length = 48 := by decide

end ImageNine
