import Mathlib

/-! Kernel checker for the finite residual full-ladder barbells in the
cyclic-two action proof. It checks literal geometry and the six integer
minors certifying collinearity of the two return words. The group-theoretic
lifting argument and completeness of the normalized roster are separate. -/
namespace Mathproofs.ErdosGyarfasTwoActionResidual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

structure Chart where
  p : Nat
  gains : List Nat
  first : List Nat
  second : List Nat
  bridge : List Nat

abbrev Raw := Int × Int × Int × Int
abbrev Edge := Nat × Nat × Nat

def edges : List Edge :=
  [(0,1,0), (1,2,0), (2,3,0), (3,4,0), (0,5,0), (1,6,0),
   (2,7,0), (3,8,0), (4,9,0), (5,6,1), (6,7,2), (7,8,3), (8,9,4)]

def gainAt : List Nat → Nat → Nat
  | [], _ => 0
  | g :: _, 0 => g
  | _ :: rest, j + 1 => gainAt rest j

def forward (C : Chart) (a b k u v : Nat) : Bool :=
  let q := 2 * C.p
  let g := if k = 0 then 0 else gainAt C.gains (k - 1)
  let x := (u / 2) % C.p
  let gₓ := g / 2
  let s := u % 2
  let y := if s = 0 then (x + gₓ) % C.p else (x + C.p - gₓ) % C.p
  (u / q == a) && (v / q == b) &&
    ((v / 2) % C.p == y) && (v % 2 == (s + g % 2) % 2)

def edgeLabel (C : Chart) (u v : Nat) : List Edge → Option Int
  | [] => none
  | (a,b,k) :: rest =>
    if forward C a b k u v then some (Int.ofNat k)
    else if forward C a b k v u then some (-(Int.ofNat k))
    else edgeLabel C u v rest

def addLabel (q : Raw) (k : Int) : Raw :=
  let (a,b,c,d) := q
  let e (i : Int) : Int := if k = i then 1 else if k = -i then -1 else 0
  (a + e 1, b + e 2, c + e 3, d + e 4)

def rawFrom (C : Chart) (s u : Nat) (a : Raw) : List Nat → Option Raw
  | [] => (edgeLabel C u s edges).map (addLabel a)
  | v :: rest =>
      match edgeLabel C u v edges with
      | none => none
      | some k => rawFrom C s v (addLabel a k) rest

def raw (C : Chart) : List Nat → Option Raw
  | [] => none
  | u :: rest => rawFrom C u u (0,0,0,0) rest

def walkway (C : Chart) (u : Nat) : List Nat → Bool
  | [] => true
  | v :: rest => (edgeLabel C u v edges).isSome && walkway C v rest

def collinear (x y : Raw) : Bool :=
  let (a,b,c,d) := x
  let (i,j,k,l) := y
  (a*j == b*i) && (a*k == c*i) && (a*l == d*i) &&
  (b*k == c*j) && (b*l == d*j) && (c*l == d*k)

def smallDyadic (n : Nat) : Bool := (n == 4) || (n == 8) || (n == 16)

def check (C : Chart) : Bool :=
  let u := C.first
  let v := C.second
  let p := C.bridge
  let interior := (p.drop 1).dropLast
  let all := u ++ v ++ interior
  let total := u.length + v.length + 2 * (p.length - 1)
  (C.p == 3 || C.p == 5 || C.p == 7 || C.p == 11) &&
  (C.gains.length == 4) && C.gains.all (fun x => decide (x < 2 * C.p)) &&
  smallDyadic u.length && smallDyadic v.length &&
  decide (2 ≤ p.length) && ((total == 16) || (total == 32) || (total == 64)) &&
  decide all.Nodup && all.all (fun x => decide (x < 20 * C.p)) &&
  u.contains (p.headD (20 * C.p)) && v.contains (p.getLastD (20 * C.p)) &&
  walkway C (p.headD (20 * C.p)) (p.drop 1) &&
  (match raw C u, raw C v with
  | some a, some b => collinear a b
  | _, _ => false)

end Mathproofs.ErdosGyarfasTwoActionResidual
