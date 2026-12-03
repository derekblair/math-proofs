"""Generate Lean checks of the clean seven-primary phase atlas."""
import json
from itertools import product
from collections import defaultdict
from pathlib import Path
HERE=Path(__file__).resolve().parent
D=json.loads((HERE/'models.json').read_text())
parts=['''import Mathproofs.Combinatorics.NonregularThetaUniversalSeven

namespace Mathproofs.NonregularThetaHighSeven
open Mathproofs.NonregularThetaCubic Mathproofs.NonregularThetaMixed Mathproofs.NonregularThetaUniversalSeven
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def horizontalLow (l m : Int) (c : Nat) (h : Phase) : Bool :=
  let (x,y,z,_) := h
  let k := if l == 1 then x else y
  x == k*l%7 && y == k*m%7 && z == k*Int.ofNat c%7

def separates (A B l m : Int) (t c z : Nat) (u : Phase) (P Q : Pos) : Bool :=
  if P.1 != Q.1 then true
  else
    let (a,b,c0) := P.2.2
    let (d,e,f) := Q.2.2
    let x := d-a
    let y := e-b
    let k := f-c0-x*b
    let h := mul 7 A B Q.2.1 (inv P.2.1)
    let v := mul 7 A B (mul 7 A B (inv u) h) u
    if x != 0 || y != 0 then
      (x%7 != 0 || y%7 != 0) &&
      ((x*m-y*l)%7 != 0 ||
       (x*m-y*l == 0 &&
         (if t == 1 then !(horizontalLow l m c v) else !(inside 7 l m t c z v))))
    else
      if k != 0 then k%7 != 0 && (t == 1 || !(inside 7 l m t c z v))
      else h.1 == 0 && h.2.1 == 0 && h.2.2.1 == 0 && h.2.2.2 != 0

def highDistinct (test : Pos → Pos → Bool) : List Pos → Bool
  | [] => true
  | p::r => r.all (test p) && highDistinct test r

def highCheck (A B l m : Int) (words : List (List Nat)) (r : MixedCase) : Bool :=
  let ((t,c,z),u,i) := r
  let w := words[i]!
  let n := w.length
  let suffix := w.drop 1 ++ [w[0]!]
  let P := mixedLift 7 A B w[0]! idPhase (0,0,0) suffix
  let (g,r0) := P[n]!.2
  (n == 4 || n == 8 || n == 16 || n == 32 || n == 64 || n == 128 || n == 256) &&
    P.length == n+1 && g == idPhase && r0 == (0,0,0) &&
    (match collect w[0]! (0,0,0,0,0) suffix with
     | none => false
     | some (x,y,r,s,t0) => x == 0 && y == 0 && r == 0 && s == 0 && t0 == 0) &&
    highDistinct (separates A B l m t c z u) (P.take n)

end Mathproofs.NonregularThetaHighSeven
''']
(HERE/'NonregularThetaHighSeven.lean').write_text('\n'.join(parts))
U=defaultdict(list)
for L,F,t,c,z,u,i in D['cases']:
    m=L[1]-7 if L[1]>3 else L[1]
    U[L[0],m,*F].append((t,c,z,tuple(u),tuple(D['words'][i])))
assert len(U)==3
for j,((l,m,A,B),rows) in enumerate(U.items()):
    assert [r[:3] for r in rows] == list(product((1,2),range(7),range(7)))
    name=f'NonregularThetaHighSevenG{j}'
    parts=['import Mathproofs.Combinatorics.NonregularThetaHighSeven',
           'namespace Mathproofs.'+name,
           'open Mathproofs.NonregularThetaCubic Mathproofs.NonregularThetaMixed Mathproofs.NonregularThetaHighSeven',
           'set_option maxHeartbeats 0','set_option maxRecDepth 16384']
    batches=[]
    for start in range(0,len(rows),5):
        chunk=rows[start:start+5]
        idx=f'B{start//5}'
        W=list({r[-1]:None for r in chunk})
        C=[(r[:3],r[3],W.index(r[-1])) for r in chunk]
        parts += [f'def words{idx} : List (List Nat) := {list(map(list,W))}',
                  f'def cases{idx} : List MixedCase := {C}',
                  f'theorem check{idx} : cases{idx}.all (highCheck {A} {B} {l} ({m}) words{idx}) = true := by decide']
        batches.append(f'cases{idx}')
    parts += [f"theorem roster : ({' ++ '.join(batches)}).map Prod.fst = grid 7 := by decide",
              f'#print axioms check{idx}', '#print axioms roster',f'end Mathproofs.{name}']
    (HERE/(name+'.lean')).write_text('\n'.join(parts)+'\n')
