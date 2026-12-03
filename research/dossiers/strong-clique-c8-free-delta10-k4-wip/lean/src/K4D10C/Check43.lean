/-
K4D10C.Check43 — kernel-reducible port of search/gen43.py `check` (rules R1–R5), for the decide-timing prototype.
native, Neon review pending. Core Lean only (no Mathlib). `check43 … = false` means: no labelling survives (vector closed).
-/
namespace K4D10C

def mem (S i : Nat) : Bool := (S >>> i) % 2 == 1

def popc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, S => popc n S + (if mem S n then 1 else 0)

def adjQ (cq : List (Nat × Nat)) (a b : Nat) : Bool :=
  cq.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- a path with exactly `len` more steps from `cur` to `tgt`, avoiding the bitmask `vis` -/
def pathEx (q : Nat) (cq : List (Nat × Nat)) (tgt : Nat) : Nat → Nat → Nat → Bool
  | 0, cur, _ => cur == tgt
  | len+1, cur, vis => (List.range q).any fun w =>
      adjQ cq cur w && !(mem vis w) && (w != tgt || len == 0) && pathEx q cq tgt len w (vis ||| (1 <<< w))

/-- pj a b j : a C[Q]-path with j vertices from a to b (j = 1: a = b) -/
def pjRaw (q : Nat) (cq : List (Nat × Nat)) (a b j : Nat) : Bool :=
  if j == 0 then false else if j == 1 then a == b else a != b && pathEx q cq b (j-1) a (1 <<< a)

def ptab (q : Nat) (cq : List (Nat × Nat)) : List (List (List Bool)) :=
  (List.range q).map fun a => (List.range q).map fun b => (List.range 8).map fun j => pjRaw q cq a b j

def get3 (t : List (List (List Bool))) (a b j : Nat) : Bool := ((t.getD a []).getD b []).getD j false

def isF (F : List (Nat × Nat)) (x y : Nat) : Bool := F.any fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x)

def dF (F : List (Nat × Nat)) (x : Nat) : Nat := (F.filter fun e => e.1 == x || e.2 == x).length

def capU (F : List (Nat × Nat)) (x : Nat) : Nat := 10 - (3 - dF F x)

def cSL (F : List (Nat × Nat)) (m : List Nat) (x y : Nat) : Nat :=
  if isF F x y then (min (m.getD x 0) (m.getD y 0)) - 2 else 0

def rB (F : List (Nat × Nat)) (m : List Nat) (x y : Nat) : Nat :=
  (List.range 4).foldl (fun best v =>
    if v != x && v != y && isF F x v && isF F y v then max best (cSL F m x v + cSL F m y v - capU F v) else best)
    (cSL F m x y)

def insertS (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertS x ys

def sortN : List Nat → List Nat
  | [] => []
  | x :: xs => insertS x (sortN xs)

/-- slack+1 of a sorted connector list (Hall on lower bounds); 0 = infeasible; 100 = no connectors -/
def slack1 (rs : List Nat) : Nat :=
  let rec go : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | r :: rest, i, acc => if r < i + 1 then 0 else go rest (i+1) (min acc (r - (i+1) + 1))
  go rs 0 100

/-- sequences of distinct U-vertices of length L -/
def seqs : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | L+1, used => (List.range 4).flatMap fun x => if used.contains x then [] else (seqs L (x :: used)).map (x :: ·)

def stepLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (stepLists n).flatMap fun s => [false :: s, true :: s]

/-- entries (u, v, k, slack+1) for every feasible U-path -/
def upEntries (F : List (Nat × Nat)) (m : List Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap fun L1 =>
    (seqs (L1+1) []).flatMap fun sq =>
      (stepLists L1).filterMap fun st =>
        let pairs := (sq.zip sq.tail).zip st
        if pairs.any (fun p => !p.2 && isF F p.1.1 p.1.2) then none else
        let rs := sortN ((pairs.filter (·.2)).map fun p => rB F m p.1.1 p.1.2)
        let s1 := slack1 rs
        if s1 == 0 then none else some (sq.headD 0, sq.getLastD 0, L1 + 1 + rs.length, s1)

def upTab (F : List (Nat × Nat)) (m : List Nat) : List (List (List Nat)) :=
  let es := upEntries F m
  (List.range 4).map fun u => (List.range 4).map fun v => (List.range 9).map fun k =>
    es.foldl (fun acc e => if e.1 == u && e.2.1 == v && e.2.2.1 == k then max acc e.2.2.2 else acc) 0

def getN3 (t : List (List (List Nat))) (a b c : Nat) : Nat := ((t.getD a []).getD b []).getD c 0

structure Ctx where
  q : Nat
  cq : List (Nat × Nat)
  F : List (Nat × Nat)
  m : List Nat
  pt : List (List (List Bool))
  up : List (List (List Nat))

def Ctx.pj (c : Ctx) (a b j : Nat) : Bool := get3 c.pt a b j
/-- bad_up u v k s := k ≥ 1 ∧ UP(u,v,k) ≥ s -/
def Ctx.badUp (c : Ctx) (u v k s : Nat) : Bool := k ≥ 1 && getN3 c.up u v k ≥ s + 1
def Ctx.degQ (c : Ctx) (a : Nat) : Nat := ((List.range c.q).filter fun b => adjQ c.cq a b).length

def UU : List (Nat × Nat) := (List.range 4).flatMap fun u => (List.range 4).map fun v => (u, v)

def Ctx.r1 (c : Ctx) (a la b lb : Nat) : Bool :=
  (List.range 8).all fun j => j == 0 || !(c.pj a b j) ||
    UU.all fun p => !(mem la p.1 && mem lb p.2 && (p.1 != p.2 || 8 - j == 1) && c.badUp p.2 p.1 (8 - j) j)

def lookup (asg : List (Nat × Nat)) (a : Nat) : Nat := match asg.find? (·.1 == a) with | some p => p.2 | none => 0

def subsetsOf (q : Nat) : List Nat := List.range (2 ^ q)

def Ctx.goodS (c : Ctx) (asg : List (Nat × Nat)) (u S : Nat) : Bool :=
  -- cover of C[Q]-edges ab with u ∉ lam a ∪ lam b
  (c.cq.all fun e => mem (lookup asg e.1) u || mem (lookup asg e.2) u || mem S e.1 || mem S e.2) &&
  -- R2 path condition
  ((List.range c.q).all fun a => !(mem S a) || (List.range c.q).all fun b => (List.range 7).all fun j =>
     j == 0 || !(c.pj a b j) || (List.range 4).all fun v =>
       !(mem (lookup asg b) v && (u != v || 7 - j == 1) && c.badUp v u (7 - j) (j + 1))) &&
  -- Ham-free
  (c.q < 7 || (List.range c.q).all fun a => (List.range c.q).all fun b =>
     !(mem S a && mem S b && a != b && c.pj a b 7))

def Ctx.adm (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : List Nat :=
  (subsetsOf c.q).filter fun S => c.goodS asg u S &&
    (List.range c.q).all fun i => !(mem S i) || !(c.goodS asg u (S - 2 ^ i))

def Ctx.compat (c : Ctx) (u S v T : Nat) : Bool :=
  (List.range c.q).all fun a => !(mem S a) || (List.range c.q).all fun b => !(mem T b) ||
    (List.range 6).all fun j => j == 0 || !(c.pj a b j && (u != v || 6 - j == 1) && c.badUp v u (6 - j) (j + 2))

def minL : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl min x

def Ctx.wcheck (c : Ctx) (asg : List (Nat × Nat)) : Bool :=
  let cnt := fun u => ((List.range c.q).filter fun a => mem (lookup asg a) u).length
  if (List.range 4).any (fun u => cnt u > capU c.F u) then false else
  let free := (List.range c.q).foldl (fun s b => s + (10 - popc 4 (lookup asg b) - c.degQ b)) 0
  let nW := fun u => c.m.getD u 0 - cnt u
  let A := fun u => c.adm asg u
  if (List.range 4).any (fun u => nW u > 0 && ((A u).isEmpty || nW u * minL ((A u).map (popc c.q)) > free)) then false else
  (List.range 4).all fun u => (List.range 4).all fun v =>
    if v < u || nW u == 0 || nW v == 0 then true
    else if u == v && nW u < 2 then true
    else if u != v && max (nW u) (nW v) < 2 then true
    else (A u).any fun S => (A v).any fun T => c.compat u S v T

def Ctx.recL (c : Ctx) : List Nat → List (Nat × Nat) → Bool
  | [], asg => c.wcheck asg
  | a :: rest, asg => (List.range 16).any fun la =>
      popc 4 la + c.degQ a ≤ 10 && c.r1 a la a la && asg.all (fun p => c.r1 a la p.1 p.2) && c.recL rest ((a, la) :: asg)

def insD (c : Ctx) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if c.degQ x > c.degQ y then x :: y :: ys else y :: insD c x ys

def orderQ (c : Ctx) : List Nat := (List.range c.q).foldr (fun a acc => insD c a acc) []

def check43 (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) : Bool :=
  let c : Ctx := { q := q, cq := cq, F := F, m := m, pt := ptab q cq, up := upTab F m }
  c.recL (orderQ c) []

end K4D10C
