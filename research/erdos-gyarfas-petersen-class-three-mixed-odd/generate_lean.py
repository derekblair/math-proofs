"""Emit finite mixed-Sylow arithmetic checks, without the graph-cover reduction."""
import json
from collections import defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
A = json.loads((HERE / 'models.json').read_text())
B = json.loads((HERE / 'class2-companion-models.json').read_text())['7']
C = json.loads((HERE / 'five-companion-models.json').read_text())
parts = ['''import Mathproofs.Combinatorics.NonregularThetaCubic

/-! Exact checks of the replacement cycle witnesses with mixed odd Sylows.
The graph-cover and group-theoretic deductions remain external. -/
namespace Mathproofs.NonregularThetaMixed
open Mathproofs.NonregularThetaCubic

set_option maxHeartbeats 0
set_option maxRecDepth 16384

abbrev Raw := Int × Int × Int
abbrev Pos := Nat × Phase × Raw
abbrev MixedCase := Scenario × Phase × Nat

def rawMul (u : Raw) (h : Phase) : Raw :=
  let (x,y,z) := u
  let (a,b,_,_) := h
  (x+a,y+b,z+x*b)

def mixedLift (p A B : Int) : Nat → Phase → Raw → List Nat → List Pos
  | a,g,x,[] => [(a,g,x)]
  | a,g,x,b::w =>
    match edges.find? (fun e => e.1 == (a,b)) with
    | none => []
    | some e => (a,g,x)::mixedLift p A B b (mul p A B g e.2) (rawMul x e.2) w

def distinguish (r s : Raw) : Bool :=
  r.1 == s.1 && r.2.1 == s.2.1 &&
    ((r.2.2-s.2.2).natAbs == 2 || (r.2.2-s.2.2).natAbs == 5)

def mixedDistinct (p A B : Int) (mode : Nat) (test : Phase → Bool) : List Pos → Bool
  | [] => true
  | (a,g,x)::tail =>
    tail.all (fun (b,h,y) =>
      a != b || !(test (mul p A B h (inv g))) || (mode == 2 && distinguish x y))
    && mixedDistinct p A B mode test tail

def mixedCheck (p A B l m : Int) (mode : Nat) (words : List (List Nat))
    (row : MixedCase) : Bool :=
  let ((t,c,z),shift,i) := row
  let w := words[i]!
  let n := w.length
  let test (h : Phase) := inside p l m t c z (if shift == idPhase then h else mul p A B (mul p A B (inv shift) h) shift)
  let P := mixedLift p A B w[0]! idPhase (0,0,0) (w.drop 1 ++ [w[0]!])
  let (g,raw) := P[n]!.2
  (n == 4 || n == 8 || n == 16 || n == 32 || n == 64 || n == 128) && P.length == n+1 &&
    test g && raw.1 == 0 && raw.2.1 == 0 && (mode == 0 || raw.2.2 == 0) &&
    mixedDistinct p A B mode test (P.take n)

''']
parts.append('end Mathproofs.NonregularThetaMixed\n')
(HERE/'NonregularThetaMixed.lean').write_text('\n'.join(parts))
for mode,p,data in ((0,5,A['5']),(0,7,A['7']),(1,7,B),(2,5,C)):
    name='NonregularThetaMixed'+('Abelian' if mode==0 else 'Companion')+str(p)
    parts=[
        'import Mathproofs.Combinatorics.NonregularThetaMixed',
        'namespace Mathproofs.'+name,
        'open Mathproofs.NonregularThetaCubic Mathproofs.NonregularThetaMixed',
        'set_option maxHeartbeats 0',
        'set_option maxRecDepth 16384',
    ]
    groups=defaultdict(list)
    for L,F,t,c,z,*q in data['cases']:
        g=tuple(q[0]) if mode==2 else (0,0,0,0)
        groups[tuple(L+F)].append((t,c,z,g,tuple(data['words'][q[-1]])))
    for j,((l,m,f1,f2),rows) in enumerate(groups.items()):
        assert [row[:3] for row in rows] == list(product((1,2),range(p),range(p)))
        batches=[]
        for start in range(0,len(rows),6):
            idx=f"M{mode}P{p}G{j}C{start//6}"
            batch=rows[start:start+6]
            W=list({row[-1]:None for row in batch})
            cases=[(r[:3],r[3],W.index(r[-1])) for r in batch]
            parts.append(f"def words{idx} : List (List Nat) := {list(map(list,W))}\n")
            parts.append(f"def cases{idx} : List MixedCase := {cases}\n")
            parts.append(f"theorem check{idx} : cases{idx}.all (mixedCheck {p} {f1} {f2} {l} {m} {mode} words{idx}) = true := by decide\n")
            batches.append(f"cases{idx}")
        group=f"M{mode}P{p}G{j}"
        parts.append(f"theorem roster{group} : ({' ++ '.join(batches)}).map Prod.fst = grid {p} := by decide\n")
        parts.append(f"#print axioms check{idx}\n#print axioms roster{group}\n")
    parts.append('end Mathproofs.'+name+'\n')
    (HERE/(name+'.lean')).write_text('\n'.join(parts))
