"""Generate a Lean arithmetic replay of the 594 finite Lie-model cases."""
import json
from collections import defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
R = json.loads((HERE / "models.json").read_text())
parts = ['''import Mathlib

/-! Finite arithmetic verification for exponent-p class-three theta-cover models.
The reduction from arbitrary graph covers to this model roster is external. -/
namespace Mathproofs.NonregularThetaCubic
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Phase := Int × Int × Int × Int
abbrev Position := Nat × Phase
abbrev Edge := (Nat × Nat) × Phase
abbrev Scenario := Nat × Nat × Nat
abbrev Case := Scenario × Nat

def idPhase : Phase := (0, 0, 0, 0)

def edges : List Edge :=
  [((0,2),(0,0,0,0)),((2,0),(0,0,0,0)),((2,1),(0,0,0,0)),((1,2),(0,0,0,0)),
   ((0,3),(1,0,0,0)),((3,0),(-1,0,0,0)),((3,4),(0,0,0,0)),
   ((4,3),(0,0,0,0)),((4,1),(0,0,0,0)),((1,4),(0,0,0,0)),
   ((0,5),(0,1,0,0)),((5,0),(0,-1,0,0)),((5,6),(0,0,0,0)),
   ((6,5),(0,0,0,0)),((6,1),(0,0,0,0)),((1,6),(0,0,0,0))]

def mul (p A B : Int) (u v : Phase) : Phase :=
  let (a,b,c,d) := u
  let (x,y,z,w) := v
  let r := a*y-b*x
  let U := A*a+B*b
  let V := A*x+B*y
  let half : Int := if p == 5 then 3 else 4
  let twelfth : Int := 3
  ((a+x)%p,(b+y)%p,(c+z+r*half)%p,(d+w+(c*V-z*U)*half+r*(V-U)*twelfth)%p)

def inv (u : Phase) : Phase :=
  let (a,b,c,d) := u
  (-a,-b,-c,-d)

def lift (p A B : Int) : Nat → Phase → List Nat → List Position
  | a,g,[] => [(a,g)]
  | a,g,b::w =>
    match edges.find? (fun e => e.1 == (a,b)) with
    | none => []
    | some e => (a,g)::lift p A B b (mul p A B g e.2) w

def inside (p l m : Int) (t c z : Nat) (g : Phase) : Bool :=
  let (x,y,k,w) := g
  -- The selected projective representative has first nonzero coordinate 1.
  let i := if l == 1 then x else y
  x == i*l%p && y == i*m%p &&
    (if t == 1 then k == i*Int.ofNat c%p && w == i*Int.ofNat z%p
     else w == (i*Int.ofNat c+k*Int.ofNat z)%p)

def distinctIn (p A B : Int) (test : Phase → Bool) : List Position → Bool
  | [] => true
  | (a,x)::w =>
    w.all (fun (b,y) => a != b || !(test (mul p A B y (inv x))))
    && distinctIn p A B test w

def check (p A B l m : Int) (words : List (List Nat)) (row : Case) : Bool :=
  let ((t,c,z),i) := row
  let w := words[i]!
  let n := w.length
  let test := inside p l m t c z
  let P := lift p A B w[0]! idPhase (w.drop 1 ++ [w[0]!])
  (n == 4 || n == 8 || n == 16 || n == 32 || n == 64) &&
    P.length == n+1 && test P[n]!.2 && distinctIn p A B test (P.take n)

def grid (p : Nat) : List Scenario :=
  [1,2].flatMap fun t =>
    (List.range p).flatMap fun c => (List.range p).map fun z => (t,c,z)

''']
for p in (5,7):
    D = R[str(p)]
    groups = defaultdict(list)
    for L,F,t,c,z,i in D["cases"]:
        groups[tuple(L+F)].append((t,c,z,D['words'][i]))
    references=[]
    for j,((l,m,A,B),scenario) in enumerate(groups.items()):
        assert [row[:3] for row in scenario] == list(product((1,2),range(p),range(p)))
        chunks=[]
        proofs=[]
        for start in range(0,len(scenario),10):
            idx=f"P{p}G{j}C{start//10}"
            batch=scenario[start:start+10]
            words=list({tuple(row[3]):None for row in batch})
            cases=[(row[:3],words.index(tuple(row[3]))) for row in batch]
            parts.append(f"def words{idx} : List (List Nat) := {list(map(list,words))}\n")
            parts.append(f"def scenarios{idx} : List Case := {cases}\n")
            parts.append(f"theorem check{idx} : scenarios{idx}.all (check {p} {A} {B} {l} {m} words{idx}) = true := by decide\n")
            chunks.append(f"scenarios{idx}")
            proofs.append(f"check{idx}")
        group=f"P{p}G{j}"
        parts.append(f"theorem roster{group} : (({' ++ '.join(chunks)}).map Prod.fst) = grid {p} := by decide\n")
        for proof in (proofs[-1],f"roster{group}"):
            parts.append(f"#print axioms {proof}\n")
parts.append("end Mathproofs.NonregularThetaCubic\n")
(HERE / "NonregularThetaCubic.lean").write_text("\n".join(parts))
