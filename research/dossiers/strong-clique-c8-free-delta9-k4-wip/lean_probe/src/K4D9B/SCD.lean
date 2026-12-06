module

public import K4D9B.QHN

/-!
K4D9B.SCD — the Bool leaf checkers `scOK` (SC-cut), `aboundM` (masked free-set bound) and `deg9OK` (Deg9SatEdge), core Lean
without Mathlib so that leaf modules stay light; soundness in K4D9B.SCB (native, Neon review pending).
-/

@[expose] public section
namespace K4D9B
open K4D10S.CS

def walkB (A : Nat) : List Nat → Bool
  | a :: b :: l => has A a b && walkB A (b :: l)
  | _ => true

def pinB (S : List Nat) (A : Nat) (p : List Nat) : Bool :=
  nodupB p && walkB A p && p.all (fun z => S.contains z)

def tauB (S : List Nat) (A : Nat) (t : List (Nat × Nat × Nat)) : Bool :=
  t.all (fun x => S.contains x.2.1 && S.contains x.2.2 && has A x.2.1 x.2.2 && x.2.1 != x.1 && x.2.2 != x.1) &&
    S.all (fun v => t.any (fun x => x.1 == v)) && !t.isEmpty

def compB (Am Bm : List Nat) (pA pB : List (List Nat)) : Bool :=
  Am.all fun a1 => Am.all fun a2 => a1 == a2 || Bm.all fun b1 => Bm.all fun b2 => b1 == b2 ||
    pA.any fun p => p.head? == some a1 && p.getLast? == some a2 &&
      pB.any fun q => q.head? == some b2 && q.getLast? == some b1 && p.length + q.length == 8

def scOK (N A : Nat) (Am Bm : List Nat) (tA tB : List (Nat × Nat × Nat)) (pA pB : List (List Nat)) : Bool :=
  Am.all (· < N) && Bm.all (· < N) && Am.all (fun a => !Bm.contains a) && tauB Am A tA && tauB Bm A tB &&
    pA.all (pinB Am A) && pB.all (pinB Bm A) && compB Am Bm pA pB

variable {N : Nat}

def aboundM (N : Nat) (R : List Nat) (M a : Nat) : Bool :=
  (List.range (2 ^ N)).all (fun S => (S &&& M) != S || !freeB N R S || decide (popc N S ≤ a))

def degA (N A v : Nat) : Nat := ((List.range N).filter (fun u => u != v && has A v u)).length

def ecount (N A : Nat) : Nat :=
  ((List.range N).flatMap (fun i => (List.range N).filter (fun j => decide (i < j) && has A i j))).length

def maskOf (S : List Nat) : Nat := S.foldl (fun m v => m ||| 2 ^ v) 0

def deg9OK (N A h0 h1 : Nat) (S9 : List Nat) (w7 : List (List Nat)) (a e : Nat) : Bool :=
  decide (h0 < N) && decide (h1 < N) && h0 != h1 && has A h0 h1 && nodupB S9 && S9.contains h0 &&
    S9.contains h1 && S9.all (fun v => decide (v < N) && degA N A v == 9) && ecount N A == e &&
    decide (2 * a < 43 - (if e ≤ 25 then 0 else 1) - e) && w7.all (pathOK N A 7) && noself N (masks N w7) &&
    aboundM N (masks N w7) (2 ^ N - 1 - maskOf S9) a

end K4D9B
end
