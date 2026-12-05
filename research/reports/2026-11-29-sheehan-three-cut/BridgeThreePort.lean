import Std
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace BridgeThreePort

abbrev E := Nat × Nat
abbrev M := List E
abbrev T := M × Nat

def ph : M := [(3,7),(5,9),(4,8)]
def real : List Nat := [0,1,2,6,10,11,12,13]
def ls := List.range 14
def bit (x i : Nat) := x.testBit i
def side (x : Nat) := ls.filter (bit x)
def other (x : Nat) := ls.filter (fun i => !(bit x i))
def compatible (x : Nat) (m : M) := m.all (fun e => bit x e.1 == bit x e.2)
def mate (m : M) (x : Nat) : Nat :=
  match m.find? (fun e => e.1 == x || e.2 == x) with
  | none => x
  | some e => if e.1 == x then e.2 else e.1
def walk (a b : M) (start : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, x =>
    let y := mate a x
    let z := mate b y
    x :: y :: (if z == start then [] else walk a b start f z)
def conn (p : List Nat) (a b : M) : Bool :=
  match p with
  | [] => true
  | x::_ => let v := walk a b x 8 x; p.all (fun y => v.contains y)

def remAt (l : List Nat) (i : Nat) := l.take i ++ l.drop (i+1)
def matchings : Nat → List Nat → List M
  | 0, [] => [[]]
  | 0, _ => []
  | _+1, [] => [[]]
  | f+1, x::xs => (List.range xs.length).flatMap fun i =>
      (matchings f (remAt xs i)).map fun m => (x, xs[i]!) :: m

def groups : List (List Nat) := [[0,1,2],[3,4],[5,6],[7,8],[9,10],[11,12,13]]
-- A pending port is the beginning of the current selected red segment.
def scan : List (List Nat) → Option Nat → M → Option M
  | [], none, m => some m
  | [], some _, _ => none
  | p::ps, none, m =>
    match p with
    | [u,v] => scan ps none ((u,v)::m)
    | [u] => scan ps (some u) m
    | _ => none
  | p::ps, some x, m =>
    match p with
    | [] => scan ps (some x) m
    | [u] => scan ps none ((x,u)::m)
    | _ => none

def req (x : Nat) : Option M := scan (groups.map (fun p => p.filter (bit x))) none []
def lift (x : Nat) (q : M) : Bool :=
  match req x with
  | none => false
  | some m => conn (side x) m q
def colorMask (m : M) (u : Nat) : Nat :=
  ((m.zipIdx).foldl (fun s (e,i) =>
    if bit u i then s ||| (1 <<< e.1) ||| (1 <<< e.2) else s) 0)

def crosses (s : Nat) (e : E) : Bool := Bool.xor (bit s e.1) (bit s e.2)

def weight (x : Nat) (ec : Bool) (t : T) : Bool :=
  let base := bit x t.1[0]!.1
  let a := (List.range 6).foldl (fun acc j =>
    if bit t.2 (j+1) then Bool.xor acc (Bool.xor base (bit x t.1[j+1]!.1)) else acc) (bit t.2 0)
  if bit t.2 7 then Bool.xor a (Bool.xor base ec) else a

def weighted (x : Nat) (ec : Bool) (q : M) (t : T) : Bool :=
  compatible x t.1 && weight x ec t &&
    conn (side x) t.1 q && conn (other x) t.1 q

def coeff (x : Nat) (ec : Bool) (q : M) (ts : List T) : Bool :=
  ts.foldl (fun acc t => Bool.xor acc (weighted x ec q t)) false

def good (x : Nat) (ec : Bool) (q : M) : Bool :=
  (lift x q || lift (16383 ^^^ x) q) && Bool.xor ec (bit x 4)

def matchCheck (shore : Nat) (ts : List T) (m : M) : Bool :=
  match m.filter (crosses shore) with
  | [e] =>
    let q := ph ++ m
    (List.range 64).all fun u =>
      let x := colorMask q u
      let ec := bit x e.1
      !(coeff x ec q ts) || good x ec q
  | _ => true

def allMatches := matchings 4 real
def plant : M := [(0,11),(1,2),(3,7),(4,8),(5,9),(6,10),(12,13)]
def planted (ts : List T) := coeff 2049 true plant ts

def t1 : List T := [
  ([(0,3),(1,4),(11,9),(12,10),(2,8),(5,7),(6,13)], 64),
  ([(0,3),(1,4),(12,9),(13,10),(2,8),(5,7),(6,11)], 64),
  ([(0,3),(1,4),(13,9),(11,10),(2,8),(5,7),(6,12)], 64),
  ([(1,3),(2,4),(11,9),(12,10),(0,8),(5,7),(6,13)], 129),
  ([(1,3),(2,4),(12,9),(13,10),(0,8),(5,7),(6,11)], 129),
  ([(1,3),(2,4),(13,9),(11,10),(0,8),(5,7),(6,12)], 129),
  ([(2,3),(0,4),(11,9),(12,10),(1,8),(5,7),(6,13)], 129),
  ([(2,3),(0,4),(12,9),(13,10),(1,8),(5,7),(6,11)], 129),
  ([(2,3),(0,4),(13,9),(11,10),(1,8),(5,7),(6,12)], 129),
  ([(0,3),(1,4),(11,9),(12,10),(2,13),(5,7),(6,8)], 17),
  ([(0,3),(1,4),(12,9),(13,10),(2,11),(5,7),(6,8)], 17),
  ([(0,3),(1,4),(13,9),(11,10),(2,12),(5,7),(6,8)], 17),
  ([(0,3),(1,4),(11,9),(12,10),(2,13),(5,8),(6,7)], 49),
  ([(0,3),(1,4),(12,9),(13,10),(2,11),(5,8),(6,7)], 49),
  ([(0,3),(1,4),(13,9),(11,10),(2,12),(5,8),(6,7)], 49),
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,8),(6,7)], 168),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,8),(6,7)], 168),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,8),(6,7)], 168)
]

def t7 : List T := [
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,7),(6,8)], 201),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,7),(6,8)], 201),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,7),(6,8)], 201),
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,8),(6,7)], 160),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,8),(6,7)], 160),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,8),(6,7)], 160)
]

def t1089 : List T := [
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,7),(6,8)], 209),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,7),(6,8)], 209),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,7),(6,8)], 209)
]

def t1095 : List T := [
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,7),(6,8)], 192),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,7),(6,8)], 192),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,7),(6,8)], 192),
  ([(2,3),(0,4),(11,9),(12,10),(1,13),(5,8),(6,7)], 49),
  ([(2,3),(0,4),(12,9),(13,10),(1,11),(5,8),(6,7)], 49),
  ([(2,3),(0,4),(13,9),(11,10),(1,12),(5,8),(6,7)], 49)
]

def t12289 : List T := [
  ([(0,3),(1,4),(12,9),(13,10),(2,8),(5,7),(6,11)], 192),
  ([(1,3),(2,4),(12,9),(13,10),(0,8),(5,7),(6,11)], 17),
  ([(1,3),(2,4),(13,9),(11,10),(0,8),(5,7),(6,12)], 136),
  ([(2,3),(0,4),(12,9),(13,10),(1,8),(5,7),(6,11)], 17),
  ([(2,3),(0,4),(13,9),(11,10),(1,8),(5,7),(6,12)], 136),
  ([(1,3),(2,4),(11,9),(12,10),(0,8),(5,13),(6,7)], 16),
  ([(1,3),(2,4),(12,9),(13,10),(0,8),(5,11),(6,7)], 49),
  ([(1,3),(2,4),(13,9),(11,10),(0,8),(5,12),(6,7)], 8),
  ([(2,3),(0,4),(11,9),(12,10),(1,8),(5,13),(6,7)], 16),
  ([(2,3),(0,4),(12,9),(13,10),(1,8),(5,11),(6,7)], 49),
  ([(2,3),(0,4),(13,9),(11,10),(1,8),(5,12),(6,7)], 8),
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,7),(6,8)], 17),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,7),(6,8)], 192),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,7),(6,8)], 17),
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,8),(6,7)], 32),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,8),(6,7)], 49),
  ([(1,3),(2,4),(13,9),(11,10),(0,12),(5,8),(6,7)], 8)
]

def t12295 : List T := [
  ([(0,3),(1,4),(11,9),(12,10),(2,13),(5,7),(6,8)], 192),
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,7),(6,8)], 192),
  ([(2,3),(0,4),(11,9),(12,10),(1,13),(5,7),(6,8)], 192),
  ([(0,3),(1,4),(11,9),(12,10),(2,13),(5,8),(6,7)], 160),
  ([(0,3),(1,4),(12,9),(13,10),(2,11),(5,8),(6,7)], 160),
  ([(1,3),(2,4),(11,9),(12,10),(0,13),(5,8),(6,7)], 160),
  ([(1,3),(2,4),(12,9),(13,10),(0,11),(5,8),(6,7)], 160),
  ([(2,3),(0,4),(11,9),(12,10),(1,13),(5,8),(6,7)], 160),
  ([(2,3),(0,4),(12,9),(13,10),(1,11),(5,8),(6,7)], 160)
]

def t13377 : List T := [
  ([(0,3),(2,4),(12,9),(13,10),(1,11),(5,8),(6,7)], 17),
  ([(0,3),(2,4),(11,9),(13,10),(1,12),(5,8),(6,7)], 8),
  ([(0,3),(2,4),(13,9),(12,10),(1,11),(5,8),(6,7)], 8),
  ([(0,3),(2,4),(12,9),(11,10),(1,13),(5,8),(6,7)], 145),
  ([(2,3),(1,4),(12,9),(13,10),(0,11),(5,8),(6,7)], 129),
  ([(2,3),(1,4),(13,9),(11,10),(0,12),(5,8),(6,7)], 160),
  ([(2,3),(1,4),(11,9),(13,10),(0,12),(5,8),(6,7)], 17),
  ([(2,3),(1,4),(13,9),(12,10),(0,11),(5,8),(6,7)], 33),
  ([(1,3),(0,4),(12,9),(13,10),(2,11),(5,8),(6,7)], 17),
  ([(1,3),(0,4),(11,9),(13,10),(2,12),(5,8),(6,7)], 129),
  ([(1,3),(0,4),(13,9),(12,10),(2,11),(5,8),(6,7)], 17),
  ([(1,3),(0,4),(12,9),(11,10),(2,13),(5,8),(6,7)], 160)
]

def t13383 : List T := [
  ([(0,3),(2,4),(13,9),(11,10),(1,12),(5,8),(6,7)], 160),
  ([(0,3),(2,4),(13,9),(12,10),(1,11),(5,8),(6,7)], 33),
  ([(2,3),(1,4),(13,9),(11,10),(0,12),(5,8),(6,7)], 160),
  ([(2,3),(1,4),(13,9),(12,10),(0,11),(5,8),(6,7)], 33),
  ([(1,3),(0,4),(13,9),(11,10),(2,12),(5,8),(6,7)], 160),
  ([(1,3),(0,4),(13,9),(12,10),(2,11),(5,8),(6,7)], 33)
]

theorem bridge7 : allMatches.all (matchCheck 7 t7) = true := by decide
 theorem plant7 : planted t7 = true := by decide
#print axioms bridge7
#print axioms plant7
theorem bridge1089 : allMatches.all (matchCheck 1089 t1089) = true := by decide
 theorem plant1089 : planted t1089 = true := by decide
#print axioms bridge1089
#print axioms plant1089
theorem bridge1095 : allMatches.all (matchCheck 1095 t1095) = true := by decide
 theorem plant1095 : planted t1095 = true := by decide
#print axioms bridge1095
#print axioms plant1095
theorem bridge12289 : allMatches.all (matchCheck 12289 t12289) = true := by decide
 theorem plant12289 : planted t12289 = true := by decide
#print axioms bridge12289
#print axioms plant12289
theorem bridge12295 : allMatches.all (matchCheck 12295 t12295) = true := by decide
 theorem plant12295 : planted t12295 = true := by decide
#print axioms bridge12295
#print axioms plant12295
theorem bridge13377 : allMatches.all (matchCheck 13377 t13377) = true := by decide
 theorem plant13377 : planted t13377 = true := by decide
#print axioms bridge13377
#print axioms plant13377
end BridgeThreePort
