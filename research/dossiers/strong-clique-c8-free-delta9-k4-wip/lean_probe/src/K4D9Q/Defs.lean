module

public import K4D9P.TabSpec

/-!
K4D9Q.Defs — Q-completeness by min-degree vertex deletion (cell (3,4) at Δ = 9; native, Neon review pending). Core Lean.
A labelled graph on `n` vertices is a row list `g` (row `b` = mask of the neighbours `a < b`); `adjR g` is its adjacency.
`extOK` checks one class `g` of level `n`: for every mask `N < 2 ^ n` the graph `g ++ [N]` on `n + 1` vertices is rejected
by its edge count, or by a vertex `a < n` of degree below that of the new vertex `n`, or carries a witness: an 8-cycle, a
listed core embedding, a listed class of level `n + 1` (with an isomorphism), or (if allowed) a disconnecting set.
-/

@[expose] public section
namespace K4D9Q
open K4D9C K4D9P

def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumR f n + f n

def cnt (f : Nat → Bool) (n : Nat) : Nat := sumR (fun a => if f a then 1 else 0) n

/-- degree of `a` among the labels `< n` -/
def dg (h : Nat → Nat → Bool) (n a : Nat) : Nat := cnt (fun b => b != a && h a b) n

/-- number of edges among the labels `< n` -/
def ec (h : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => ec h n + cnt (fun a => h a n) n

def adjR (g : List Nat) (a b : Nat) : Bool :=
  if a < b then mem (g.getD b 0) a else if b < a then mem (g.getD a 0) b else false

def allLt (n : Nat) (l : List Nat) : Bool := l.all fun x => decide (x < n)

def nodupB : List Nat → Bool
  | [] => true
  | x :: t => !t.contains x && nodupB t

def cycOK (g : List Nat) (l : List Nat) : Bool :=
  (List.range l.length).all fun i => adjR g (l.getD i 0) (l.getD ((i + 1) % l.length) 0)

inductive Wit where
  | c8 : List Nat → Wit
  | core : Nat → List Nat → Wit
  | cls : Nat → List Nat → Wit
  | disc : Nat → Wit

/-- a core: number of vertices and edge list -/
abbrev Core := Nat × List (Nat × Nat)

def witOK (m : Nat) (cores : List Core) (L : List (List Nat)) (disc : Bool) (G : List Nat) : Wit → Bool
  | .c8 l => decide (l.length = 8) && allLt m l && nodupB l && cycOK G l
  | .core c φ => decide (c < cores.length) && decide (φ.length = (cores.getD c (0, [])).1) && allLt m φ && nodupB φ &&
      (cores.getD c (0, [])).2.all fun p => adjR G (φ.getD p.1 0) (φ.getD p.2 0)
  | .cls j σ => decide (j < L.length) && decide (σ.length = m) && allLt m σ && nodupB σ &&
      (List.range m).all fun a => (List.range m).all fun b => adjR (L.getD j []) a b == adjR G (σ.getD a 0) (σ.getD b 0)
  | .disc S => disc && decide (S < 2 ^ m) && decide (0 < S) && decide (S + 1 < 2 ^ m) &&
      (List.range m).all fun a => (List.range m).all fun b => !(mem S a && !mem S b && adjR G a b)

/-- rejection of `g ++ [N]` (n + 1 vertices) by the edge count window or by the minimum-degree normalisation -/
def rej (n th Emax : Nat) (g : List Nat) (N : Nat) : Bool :=
  let G := g ++ [N]
  decide (ec (adjR G) (n + 1) < th) || decide (Emax < ec (adjR G) (n + 1)) ||
    (List.range n).any fun a => decide (dg (adjR G) (n + 1) a < dg (adjR G) (n + 1) n)

def extOK (n th Emax : Nat) (cores : List Core) (L : List (List Nat)) (disc : Bool) (g : List Nat)
    (wit : List (Nat × Wit)) : Bool :=
  ((List.range (2 ^ n)).filter fun N => !rej n th Emax g N) == wit.map (·.1) &&
    wit.all fun w => witOK (n + 1) cores L disc (g ++ [w.1]) w.2

/-- `extOK` with the class degrees `degs` and edge count `ecg` supplied (checked once; see K4D9Q.Fast) -/
def rejF (n th Emax : Nat) (degs : List Nat) (ecg N : Nat) : Bool :=
  let k := cnt (fun a => mem N a) n
  decide (ecg + k < th) || decide (Emax < ecg + k) ||
    (List.range n).any fun a => decide (degs.getD a 0 + (if mem N a then 1 else 0) < k)

def extOKf (n th Emax : Nat) (cores : List Core) (L : List (List Nat)) (disc : Bool) (g : List Nat)
    (degs : List Nat) (ecg : Nat) (wit : List (Nat × Wit)) : Bool :=
  decide (g.length = n) && degs == (List.range n).map (dg (adjR g) n) && ecg == ec (adjR g) n &&
  ((List.range (2 ^ n)).filter fun N => !rejF n th Emax degs ecg N) == wit.map (·.1) &&
    wit.all fun w => witOK (n + 1) cores L disc (g ++ [w.1]) w.2

/-- a level-`n` class list is a list of row lists of length `n`, rows below `2 ^ b` -/
def rowsOK (n : Nat) (g : List Nat) : Bool :=
  decide (g.length = n) && (List.range n).all fun b => decide (g.getD b 0 < 2 ^ b)

end K4D9Q
end
