module

public import K4D9U5.UW

/-
K4D9U5.Check (module copy of K4D9C5.Check43b, unchanged definitions) — K4D9C5.Check43b — optimized kernel-reducible port (precomputed bitmask tables) of search/gen43.py `check` (rules R1–R5), for the decide-timing prototype.
K4D9U5 copy by nu3/mknu.py + hand patch nu3/patch_5/Check.lean (witness-checked upEntries via UW5); native, Neon review pending. Core Lean only (no Mathlib). `check43 … = false` means: no labelling survives (vector closed).
-/
@[expose] public section
namespace K4D9C5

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

def capU (F : List (Nat × Nat)) (x : Nat) : Nat := 9 - (4 - dF F x)

def cSL (F : List (Nat × Nat)) (m : List Nat) (x y : Nat) : Nat :=
  if isF F x y then (min (m.getD x 0) (m.getD y 0)) - 2 else 0

def rB (F : List (Nat × Nat)) (m : List Nat) (x y : Nat) : Nat :=
  (List.range 5).foldl (fun best v =>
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
  | L+1, used => (List.range 5).flatMap fun x => if used.contains x then [] else (seqs L (x :: used)).map (x :: ·)

def stepLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (stepLists n).flatMap fun s => [false :: s, true :: s]

/-- list duplicate-freeness as a Bool -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- the witness skeletons stored for (F, m) in `UW5` (K4D9C5.UW; none: no entries) -/
def uwOf (F : List (Nat × Nat)) (m : List Nat) : List (List Nat × List Bool) :=
  match UW5.find? (fun r => r.1 == F && r.2.1 == m) with
  | some r => r.2.2
  | none => []

/-- entries (u, v, k, slack+1) for the stored U-path skeletons (K4D9U5: witness-checked, DESIGN_NU 2.2; any sublist of the
exhaustive K4D9P list is sound, since `up` is only used positively) -/
def upEntries (F : List (Nat × Nat)) (m : List Nat) : List (Nat × Nat × Nat × Nat) :=
  (uwOf F m).filterMap fun w =>
    let sq := w.1; let st := w.2
    if !(sq != [] && nodupB sq && sq.all (fun x => decide (x < 5)) && st.length + 1 == sq.length) then none else
    let pairs := (sq.zip sq.tail).zip st
    if pairs.any (fun p => !p.2 && isF F p.1.1 p.1.2) then none else
    let rs := sortN ((pairs.filter (·.2)).map fun p => rB F m p.1.1 p.1.2)
    let s1 := slack1 rs
    if s1 == 0 then none else some (sq.headD 0, sq.getLastD 0, sq.length + rs.length, s1)

def upTab (F : List (Nat × Nat)) (m : List Nat) : List (List (List Nat)) :=
  let es := upEntries F m
  (List.range 5).map fun u => (List.range 5).map fun v => (List.range 9).map fun k =>
    es.foldl (fun acc e => if e.1 == u && e.2.1 == v && e.2.2.1 == k then max acc e.2.2.2 else acc) 0

def getN3 (t : List (List (List Nat))) (a b c : Nat) : Nat := ((t.getD a []).getD b []).getD c 0


def getL (t : List Nat) (i : Nat) : Nat := t.getD i 0
def getLL (t : List (List Nat)) (i j : Nat) : Nat := (t.getD i []).getD j 0

structure Ctx where
  q : Nat
  cq : List (Nat × Nat)
  F : List (Nat × Nat)
  m : List Nat
  degQ : List Nat
  /-- r1forb[a][b] : 16-bit mask of (u,v) (bit 4u+v) with ∃ j, pj a b j ∧ (u ≠ v ∨ j = 7) ∧ badUp v u (8-j) j -/
  r1forb : List (List Nat)
  /-- r2bad[u][b] : 4-bit... mask over a: bit a set iff ∃ j, pj a b j ∧ ∃ v (bit of lam b), (u≠v ∨ j=6) ∧ badUp v u (7-j) (j+1);
      stored per (u, b, v) as a q-bit mask of a -/
  r2bad : List (List (List Nat))
  /-- h7[a] : mask of b with a 7-vertex path a..b -/
  h7 : List Nat
  /-- conf[u][v][a] : mask of b with ∃ j ∈ 1..5, pj a b j ∧ (u≠v ∨ j=5) ∧ badUp v u (6-j) (j+2) -/
  conf : List (List (List Nat))

def mkCtx (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) : Ctx :=
  let pt := ptab q cq
  let up := upTab F m
  let pj := fun a b j => get3 pt a b j
  let badUp := fun u v k s => k ≥ 1 && getN3 up u v k ≥ s + 1
  let maskOf := fun (p : Nat → Bool) => (List.range q).foldl (fun acc b => if p b then acc + 2 ^ b else acc) 0
  { q := q, cq := cq, F := F, m := m,
    degQ := (List.range q).map fun a => ((List.range q).filter fun b => adjQ cq a b).length,
    r1forb := (List.range q).map fun a => (List.range q).map fun b =>
      (List.range 25).foldl (fun acc uv =>
        let u := uv / 5; let v := uv % 5
        if (List.range 8).any (fun j => j != 0 && pj a b j && (u != v || j == 7) && badUp v u (8 - j) j)
        then acc + 2 ^ uv else acc) 0,
    r2bad := (List.range 5).map fun u => (List.range q).map fun b => (List.range 5).map fun v =>
      maskOf fun a => (List.range 7).any fun j => j != 0 && pj a b j && (u != v || j == 6) && badUp v u (7 - j) (j + 1),
    h7 := (List.range q).map fun a => maskOf fun b => a != b && pj a b 7,
    conf := (List.range 5).map fun u => (List.range 5).map fun v => (List.range q).map fun a =>
      maskOf fun b => (List.range 6).any fun j => j != 0 && pj a b j && (u != v || j == 5) && badUp v u (6 - j) (j + 2) }

def lookup (asg : List (Nat × Nat)) (a : Nat) : Nat := match asg.find? (·.1 == a) with | some p => p.2 | none => 0

def Ctx.r1 (c : Ctx) (a la b lb : Nat) : Bool :=
  let f := getLL c.r1forb a b
  f == 0 || (List.range 25).all fun uv => !(mem f uv && mem la (uv / 5) && mem lb (uv % 5))

def Ctx.bmask (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : Nat :=
  (List.range c.q).foldl (fun acc b =>
    (List.range 5).foldl (fun acc2 v => if mem (lookup asg b) v then acc2 ||| ((((c.r2bad.getD u []).getD b []).getD v 0)) else acc2) acc) 0

def Ctx.coverOK (c : Ctx) (asg : List (Nat × Nat)) (u S : Nat) : Bool :=
  c.cq.all fun e => mem (lookup asg e.1) u || mem (lookup asg e.2) u || mem S e.1 || mem S e.2

def Ctx.hamfree (c : Ctx) (S : Nat) : Bool :=
  (List.range c.q).all fun a => !(mem S a) || (getL c.h7 a &&& S) == 0

def Ctx.adm (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : List Nat :=
  let B := c.bmask asg u
  (List.range (2 ^ c.q)).filter fun S => (S &&& B) == 0 && c.hamfree S && c.coverOK asg u S &&
    (List.range c.q).all fun i => !(mem S i) || !(c.coverOK asg u (S - 2 ^ i))

def Ctx.compat (c : Ctx) (u S v T : Nat) : Bool :=
  (List.range c.q).all fun a => !(mem S a) || ((((c.conf.getD u []).getD v []).getD a 0) &&& T) == 0

def minL : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl min x

def Ctx.wcheck (c : Ctx) (asg : List (Nat × Nat)) : Bool :=
  let cnt := fun u => ((List.range c.q).filter fun a => mem (lookup asg a) u).length
  if (List.range 5).any (fun u => cnt u > capU c.F u) then false else
  let free := (List.range c.q).foldl (fun s b => s + (9 - popc 5 (lookup asg b) - getL c.degQ b)) 0
  let nW := fun u => c.m.getD u 0 - cnt u
  let A := fun u => c.adm asg u
  if (List.range 5).any (fun u => nW u > 0 && ((A u).isEmpty || nW u * minL ((A u).map (popc c.q)) > free)) then false else
  (List.range 5).all fun u => (List.range 5).all fun v =>
    if v < u || nW u == 0 || nW v == 0 then true
    else if u == v && nW u < 2 then true
    else if u != v && max (nW u) (nW v) < 2 then true
    else (A u).any fun S => (A v).any fun T => c.compat u S v T

def Ctx.recL (c : Ctx) : List Nat → List (Nat × Nat) → Bool
  | [], asg => c.wcheck asg
  | a :: rest, asg => (List.range 32).any fun la =>
      popc 5 la + getL c.degQ a ≤ 9 && c.r1 a la a la && asg.all (fun p => c.r1 a la p.1 p.2) && c.recL rest ((a, la) :: asg)

def insD (c : Ctx) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if getL c.degQ x > getL c.degQ y then x :: y :: ys else y :: insD c x ys

def orderQ (c : Ctx) : List Nat := (List.range c.q).foldr (fun a acc => insD c a acc) []

def check43 (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) : Bool :=
  let c := mkCtx q cq F m
  c.recL (orderQ c) []

end K4D9C5
end
