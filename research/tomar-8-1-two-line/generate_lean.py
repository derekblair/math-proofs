import json
from itertools import combinations
from pathlib import Path
x=json.loads(Path("WITNESS.json").read_text())
P=x["parallel"];All=sum(P,[]);owner={tuple(t):j for j,t in enumerate(All)}
adj=[set()for _ in range(27)]
for k in [3,4,5,6]:
    for t in P[k]:
        for u,v in combinations(t,2):adj[u].add(v);adj[v].add(u)
Q=[0];v={0:(0,0)}
for i in Q:
    for j in sorted(adj[i]):
        if j not in v:
            v[j]=(v[i][0]+1,i);Q.append(j)
assert len(v)==27
def vec(t):return "("+",".join(map(str,t))+")"
def lst(t):return "["+",".join(map(str,t))+"]"
head='''import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Basic

namespace TwoLine

abbrev Pt := Fin 27
abbrev Bd := Fin 117
abbrev Role := Fin 13
abbrev Vec := Fin 3 × Fin 3 × Fin 3
abbrev Triple := Pt × Pt × Pt
abbrev Two := Fin 2
abbrev Nine := Fin 9

'''
head+="def tris : List Triple := "+lst(map(vec,All))+"\n"
head+="def labels : List Vec := "+lst(map(vec,x["labels"]))+"\n"
head+="def axes : List Vec := "+lst(map(vec,x["lines"]))+"\n"
head+="def cert : List (List (List Bd)) :=\n  "+lst(lst(lst(owner[tuple(t)] for t in C) for C in R) for R in x["orthogonal"])+"\n"
head+="def ranks : List Nat := "+lst(v[i][0] for i in range(27))+"\n"
head+="def parents : List Pt := "+lst(v[i][1] for i in range(27))+"\n"
Path('WitnessData.lean').write_text(head+"\nend TwoLine\n")
