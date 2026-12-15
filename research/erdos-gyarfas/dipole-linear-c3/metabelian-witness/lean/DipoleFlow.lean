import Lean

namespace DipoleFlow

set_option maxRecDepth 8192

abbrev Edge := Int × Int × Nat
abbrev Flow := List (Edge × Int)
structure State where
  side : Bool
  x : Int
  y : Int
  edges : Flow
deriving DecidableEq, Inhabited

def origin : State := ⟨false, 0, 0, []⟩

def step (s : State) (letter : Nat) : State :=
  let d : Int := if s.side then -1 else 1
  let x := s.x + (if letter = 1 then d else 0)
  let y := s.y + (if letter = 2 then d else 0)
  let a := if s.side then x else s.x
  let b := if s.side then y else s.y
  ⟨!s.side,x,y,if letter = 0 then s.edges else ((a,b,letter),d)::s.edges⟩

def traceAux (s : State) : List Nat → List State
  | [] => [s]
  | a::as => s :: traceAux (step s a) as

def trace (w : List Nat) := traceAux origin w

def w32 : List Nat := [1,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2,0,1,2,1,0,2,1,0,1,0,2,0,1,2,0]
def wAb : List Nat := [0,1,0,1,0,1,2,0,1,0,2,0,1,2,1,2]
def wPlus : List Nat := [0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2]
def wMinus : List Nat := [0,1,0,1,0,1,2,0,1,2,1,0,2,0,1,2]

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a::as => as.map (a, ·) ++ pairs as

def sameShore (w : List Nat) : List (State × State) :=
  (pairs ((trace w).take w.length)).filter (fun (a,b) => a.side == b.side)

def zeroWinding (a b : State) : Bool := a.x == b.x && a.y == b.y

def flow (a b : State) : Flow :=
  b.edges ++ a.edges.map (fun (e,n) => (e,-n))

def c (f : Flow) (e : Edge) : Int :=
  (f.filter (fun (x,_) => x == e)).foldl (fun (s : Int) (_,n) => s+n) 0

abbrev Cell := Int × Int × Int

def cells (f : Flow) : List Cell :=
  let pts := ((f.filter (fun ((_,_,k),_) => k == 1)).map (fun ((i,j,_),_) => (i,j)) )
  let lo := pts.foldl (fun a p => min a p.2) 0
  let hi := pts.foldl (fun a p => max a p.2) 0
  let xlo := pts.foldl (fun a p => min a p.1) 0
  let xhi := pts.foldl (fun a p => max a p.1) 0
  ((List.range ((xhi-xlo+1).toNat)).flatMap (fun (i : Nat) =>
    let x := xlo + (i : Int)
    (List.range ((hi-lo+1).toNat)).map (fun (j : Nat) =>
      let y := lo + (j : Int)
      (x,y,(f.filter (fun ((i,t,k),_) => i == x && decide (t ≤ y) && k == 1)).foldl (fun (s : Int) (_,n) => s+n) 0)
      ))).filter (fun (_,_,n) => n != 0)

def boundary (cs : List Cell) : Flow :=
  cs.flatMap fun (x,y,n) => [((x,y,1),n),((x+1,y,2),n),((x,y+1,1),-n),((x,y,2),-n)]

def eqFlow (f g : Flow) : Bool :=
  ((f ++ g).map Prod.fst ).all (fun e => c f e == c g e)

theorem eqFlow_sound (f g : Flow) (h : eqFlow f g = true) :
    ∀ e : Edge, c f e = c g e := by
  intro e
  by_cases hm : e ∈ (f ++ g).map Prod.fst
  · exact beq_iff_eq.mp (List.all_eq_true.mp h e hm)
  · have absent (F : Flow) (hf : ∀ a ∈ F, a ∈ f ++ g) : c F e = 0 := by
      unfold c
      have hn : F.filter (fun x => x.1 == e) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx he
        exact hm (List.mem_map.mpr ⟨x, hf x hx, beq_iff_eq.mp he⟩)
      rw [hn]
      rfl
    rw [absent f (fun _ hx => List.mem_append_left g hx),
        absent g (fun _ hx => List.mem_append_right f hx)]

def shape (cs : List Cell) : List Cell :=
  match cs with
  | [] => []
  | (x,y,n)::_ => cs.map fun (a,b,m) => (a-x,b-y,n*m)

def wordPairShapes (w : List Nat) : List (List Cell) :=
  ((sameShore w).filter (fun (a,b) => zeroWinding a b)).map
    (fun (a,b) => shape (cells (flow a b)))

def allWindingSmall (w : List Nat) : Bool :=
  (sameShore w).all (fun (a,b) => decide ((a.x-b.x).natAbs+(a.y-b.y).natAbs ≤ 4))

def allBoundaries (w : List Nat) : Bool :=
  let S := (sameShore w).filter (fun (a,b) => zeroWinding a b)
  ((origin,(trace w).getLast!)::S).all (fun (a,b) =>
    let f := flow a b
    eqFlow (boundary (cells f)) f)

def endAtOrigin (w : List Nat) : Bool :=
  let q := (trace w).getLast!
  q.side == false && zeroWinding q origin

def dedup {α : Type} [BEq α] : List α → List α
  | [] => []
  | a::as => if as.any (· == a) then dedup as else a :: dedup as

def reduced (e : Int) (cs : List Cell) : List Cell :=
  let es := cs.map fun (x,y,n) => (x % 2,y, if x / 2 % 2 == 0 then n else e*n)
  let support := dedup (es.map (fun (x,y,_) => (x,y)))
  (support.map fun (x,y) =>
    (x,y, (es.filter (fun (u,v,_) => u == x && v == y)).foldl (fun a (_,_,n) => a+n) 0)).filter (fun (_,_,n) => n != 0)

def signsGood (e : Int) (w : List Nat) : Bool :=
  let endFlow := flow origin (trace w).getLast!
  let S := (sameShore w).filter (fun (a,b) => zeroWinding a b)
  (reduced e (cells endFlow)).isEmpty && S.length == 3 &&
  S.all (fun (a,b) =>
    (reduced e (cells (flow a b))).foldl (fun s (_,_,n) => s+n.natAbs) 0 == 1)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem profile32 :
  let s := wordPairShapes w32
  s.length = 28 ∧ s.count [(0,0,1)] = 22 ∧
    s.count [(0,0,1),(2,0,1)] = 3 ∧ s.count [(0,0,1),(2,0,-1)] = 3 := by decide

set_option maxHeartbeats 2000000 in
theorem allowed32 :
    (wordPairShapes w32).all (fun x =>
      x == [(0,0,1)] || x == [(0,0,1),(2,0,1)] || x == [(0,0,1),(2,0,-1)]) = true := by decide

def signedLetters (side : Bool) : List Nat → List Int
  | [] => []
  | a::as =>
    if a=0 then signedLetters (!side) as
    else ((if side then -(a : Int) else (a : Int)) :: signedLetters (!side) as)

def invert (w : List Int) := w.reverse.map (fun x => -x)

theorem commutatorTape :
    let u : List Int := [1,1,-2,-1,2,-1]
    let v : List Int := [-1,-2,1,2]
    let w := signedLetters false w32
    w.drop 1 ++ w.take 1 = u ++ v ++ invert u ++ invert v ∧
    [u,v].all (fun x => x.count 1 == x.count (-1) && x.count 2 == x.count (-2)) = true := by decide

def proper (w : List Nat) : Bool :=
  w.all (fun i => decide (i < 3)) &&
    ((w.zip (w.drop 1 ++ w.take 1)).all (fun (i,j) => i != j))

theorem lengthsAndSeams :
    w32.length = 32 ∧ wAb.length = 16 ∧ wPlus.length = 16 ∧ wMinus.length = 16 ∧
    [w32,wAb,wPlus,wMinus].all proper = true := by decide

theorem endpoint32 : endAtOrigin w32 = true ∧
    eqFlow (flow origin (trace w32).getLast!) [] = true := by decide

theorem endpoints16 : (endAtOrigin wAb && endAtOrigin wPlus && endAtOrigin wMinus) = true := by decide

set_option maxHeartbeats 2000000 in
theorem winding : ([w32,wAb,wPlus,wMinus].all allWindingSmall) = true := by decide

set_option maxHeartbeats 3000000 in
theorem boundaries : ([w32,wAb,wPlus,wMinus].all allBoundaries) = true := by decide

theorem abelianNoRepeat : (wordPairShapes wAb).isEmpty = true := by decide

set_option maxHeartbeats 1000000 in
theorem signs : (signsGood 1 wPlus && signsGood (-1) wMinus) = true := by decide

#print axioms commutatorTape
#print axioms eqFlow_sound
#print axioms allowed32
#print axioms lengthsAndSeams
#print axioms profile32
#print axioms endpoint32
#print axioms endpoints16
#print axioms winding
#print axioms boundaries
#print axioms abelianNoRepeat
#print axioms signs
end DipoleFlow
