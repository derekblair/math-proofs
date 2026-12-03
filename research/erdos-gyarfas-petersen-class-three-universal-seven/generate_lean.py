"""Generate integral, degree-three Magnus and selected-Sylow replay."""
import json
from collections import defaultdict
from itertools import product
from pathlib import Path

HERE=Path(__file__).resolve().parent
D=json.loads((HERE/'models.json').read_text())
parts=['''import Mathproofs.Combinatorics.NonregularThetaMixed

/-! Integral Magnus closure and finite orbit verification. -/
namespace Mathproofs.NonregularThetaUniversalSeven
open Mathproofs.NonregularThetaCubic Mathproofs.NonregularThetaMixed
set_option maxHeartbeats 0
set_option maxRecDepth 16384

abbrev MagnusFive := Int × Int × Int × Int × Int

def magnusStep (v : MagnusFive) (g : Phase) : MagnusFive :=
  let (x,y,xy,xxy,xyy) := v
  let (a,b,_,_) := g
  -- Coefficients of X,Y,XY,XXY,XYY under right multiplication.
  (x+a, y+b, xy+x*b, xxy+(x*(x-1)/2)*b,
    xyy+xy*b+(if b == -1 then x else 0))

def collect : Nat → MagnusFive → List Nat → Option MagnusFive
  | _,v,[] => some v
  | a,v,b::r =>
    match edges.find? (fun e => e.1 == (a,b)) with
    | none => none
    | some e => collect b (magnusStep v e.2) r

def universalCheck (A B l m : Int) (words : List (List Nat))
    (r : MixedCase) : Bool :=
  let w := words[r.2.2]!
  mixedCheck 7 A B l m 1 words r &&
    (match collect w[0]! (0,0,0,0,0) (w.drop 1 ++ [w[0]!]) with
     | none => false
     | some (x,y,c,d,e) => x == 0 && y == 0 && c == 0 && d == 0 && e == 0)

''']
groups=defaultdict(list)
for L,F,t,c,z,g,i in D['cases']:
    groups[tuple(L+F)].append((t,c,z,tuple(g),tuple(D['words'][i])))
for j,((l,m,A,B),rows) in enumerate(groups.items()):
    assert [r[:3] for r in rows] == list(product((1,2),range(7),range(7)))
    keys=[]
    for start in range(0,len(rows),5):
        idx=f"G{j}C{start//5}"
        chunk=rows[start:start+5]
        words=list({r[-1]:None for r in chunk})
        cases=[(r[:3],r[3],words.index(r[-1])) for r in chunk]
        parts.append(f"def words{idx} : List (List Nat) := {list(map(list,words))}\n")
        parts.append(f"def cases{idx} : List MixedCase := {cases}\n")
        parts.append(f"theorem check{idx} : cases{idx}.all (universalCheck {A} {B} {l} {m} words{idx}) = true := by decide\n")
        keys.append(f"cases{idx}")
    parts.append(f"theorem rosterG{j} : ({' ++ '.join(keys)}).map Prod.fst = grid 7 := by decide\n")
    parts.append(f"#print axioms check{idx}\n#print axioms rosterG{j}\n")
parts.append('end Mathproofs.NonregularThetaUniversalSeven\n')
(HERE/'NonregularThetaUniversalSeven.lean').write_text('\n'.join(parts))
