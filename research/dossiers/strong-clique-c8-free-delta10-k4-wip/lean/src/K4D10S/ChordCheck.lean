/-
K4D10S.ChordCheck — core-Lean replay checker for Lemma CH(n) certificates (PROOF §S; native, Neon review pending).
Preorder instruction list: `f c` (forbid the edge c0c1, witness 8-cycle c), `l v` (leaf: deg v + #allowed v < 4),
`b v` (branch on all allowed w of v, in increasing order; children follow). Graph state: adjacency / forbidden bitmasks.
`check n L cert = true` is meant to imply: no C8-free graph on Fin n with min degree ≥ 4 contains the cycle 0…L−1
(soundness proof is the next step; this file measures kernel cost).
-/
namespace K4D10S.Chord

inductive Ins | f (c : List Nat) | l (v : Nat) | b (v : Nat) | g (code : Nat)
  deriving Repr

/-- graph state = one Nat, bit 16a+b ⇔ a~b (both directions stored; all operations are GMP-accelerated in the kernel) -/
def has (A : Nat) (a b : Nat) : Bool := (A >>> (16 * a + b)) &&& 1 == 1
def add (A : Nat) (a b : Nat) : Nat := A ||| 2 ^ (16 * a + b) ||| 2 ^ (16 * b + a)

def deg (n : Nat) (A : Nat) (v : Nat) : Nat := ((List.range n).filter (fun w => has A v w)).length
def allowed (n : Nat) (A F : Nat) (v : Nat) : List Nat :=
  (List.range n).filter (fun w => w != v && !has A v w && !has F v w)

def nodupB : List Nat → Bool
  | [] => true
  | x :: t => !t.contains x && nodupB t

/-- witness: 8 distinct vertices < n, c0c1 undecided, every other cyclic pair a current edge -/
def witOK (n : Nat) (A F : Nat) (c : List Nat) : Bool :=
  c.length == 8 && nodupB c && c.all (· < n) &&
  (let a := c.getD 0 0; let b := c.getD 1 0
   !has A a b && !has F a b &&
   (List.range 7).all (fun i => has A (c.getD (i+1) 0) (c.getD ((i+2) % 8) 0)))

structure Fr where
  A : Nat
  F : Nat
  v : Nat
  cur : Nat
  rest : List Nat

/-- after a subtree is done: move to the next sibling, popping finished frames -/
def finish (n : Nat) : List Fr → Option (Nat × Nat × List Fr)
  | [] => none
  | fr :: st =>
    let F' := add fr.F fr.v fr.cur
    match fr.rest with
    | w :: r => some (add fr.A fr.v w, F', { fr with F := F', cur := w, rest := r } :: st)
    | [] => finish n st

/-- run the instruction list; `done` = the whole tree has been closed -/
def run (n : Nat) : List Ins → Nat → Nat → List Fr → Bool → Bool
  | [], _, _, _, done => done
  | _ :: _, _, _, _, true => false
  | Ins.f c :: is, A, F, st, false =>
      witOK n A F c && run n is A (add F (c.getD 0 0) (c.getD 1 0)) st false
  | Ins.g x :: is, A, F, st, false =>
      let c := (List.range 8).map (fun i => (x >>> (4 * i)) % 16)
      witOK n A F c && run n is A (add F (c.getD 0 0) (c.getD 1 0)) st false
  | Ins.l v :: is, A, F, st, false =>
      decide (deg n A v + (allowed n A F v).length < 4) &&
      (match finish n st with
       | none => run n is A F [] true
       | some (A', F', st') => run n is A' F' st' false)
  | Ins.b v :: is, A, F, st, false =>
      decide (deg n A v < 4) &&
      (match allowed n A F v with
       | [] => false
       | w :: r => run n is (add A v w) F ({ A := A, F := F, v := v, cur := w, rest := r } :: st) false)

/-- packed witness: 8 vertices, 4 bits each, c0 in the low bits -/
def unpack (x : Nat) : List Nat := (List.range 8).map (fun i => (x >>> (4 * i)) % 16)

def cyc (n L : Nat) : Nat :=
  (List.range L).foldl (fun A i => add A i ((i + 1) % L)) 0

def check (n L : Nat) (cert : List Ins) : Bool := run n cert (cyc n L) 0 [] false

end K4D10S.Chord
