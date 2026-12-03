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

def magnusId : Array Int := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def magnusStep (v : Array Int) (g : Phase) : Array Int :=
  let (x,y,_,_) := g
  if x == 0 && y == 0 then v else
    let k : Int := if x == 0 then y else x
    let b : Nat := if x == 0 then 1 else 0
    -- Index j-1 represents the binary word obtained by removing
    -- the leading sentinel 1 from j.
    (List.range 15).toArray.map fun i =>
      let j := i+1
      v[i]! +
        (if j >= 2 && j%2 == b then k*v[j/2-1]! else 0) +
        (if k == -1 && j >= 4 && j%4 == 3*b then v[j/4-1]! else 0) +
        (if k == -1 && j >= 8 && j%8 == 7*b then -v[j/8-1]! else 0)

def collect : Nat → Array Int → List Nat → Option (Array Int)
  | _,v,[] => some v
  | a,v,b::r =>
    match edges.find? (fun e => e.1 == (a,b)) with
    | none => none
    | some e => collect b (magnusStep v e.2) r

def universalCheck (A B l m : Int) (words : List (List Nat))
    (r : MixedCase) : Bool :=
  let w := words[r.2.2]!
  mixedCheck 7 A B l m 1 words r &&
    collect w[0]! magnusId (w.drop 1 ++ [w[0]!]) == some magnusId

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
