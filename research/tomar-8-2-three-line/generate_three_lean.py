import json
from itertools import combinations
from pathlib import Path
x=json.loads(Path("THREE-WITNESS.json").read_text())
P=x["parallel"];All=sum(P,[]);owner={tuple(t):j for j,t in enumerate(All)}
def vec(t):return "("+",".join(map(str,t))+")"
def lst(t):return "["+",".join(map(str,t))+"]"
head='''import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Basic

namespace ThreeLine

abbrev Pt := Fin 27
abbrev Bd := Fin 117
abbrev Role := Fin 13
abbrev Vec := Fin 3 × Fin 3 × Fin 3
abbrev Triple := Pt × Pt × Pt
abbrev Three := Fin 3
abbrev Nine := Fin 9

'''
head+="def tris : List Triple := "+lst(map(vec,All))+"\n"
head+="def labels : List Vec := "+lst(map(vec,x["labels"]))+"\n"
head+="def axes : List Vec := "+lst(map(vec,x["lines"]))+"\n"
head+="def cert : List (List (List Bd)) :=\n  "+lst(lst(lst(owner[tuple(t)] for t in C) for C in R) for R in x["orthogonal"])+"\n"
Path('ThreeWitnessData.lean').write_text(head+"\nend ThreeLine\n")
