from pathlib import Path
from witness import check_file
B,M,R,L,N=check_file(Path('quads/040-3-4.TD.log'))[0]
roles=sum(B,[])
index={t:i for i,t in enumerate(roles)}
O=[[[index[t]for t in row]for row in res]for res in R]
def component_labels(m):
 adj=[set()for _ in range(27)]
 for i,X in enumerate(B):
  if m>>i&1:
   for t in X:
    for p in t:adj[p].update(t)
 lab=[-1]*27
 for r in range(3):
  W=[lab.index(-1)]
  lab[W[0]]=r
  for p in W:
   for q in adj[p]:
    if lab[q]<0:lab[q]=r;W.append(q)
  assert len(W)==9
 return lab
def f(x):
 if isinstance(x,tuple):return '('+','.join(map(f,x))+')'
 if isinstance(x,list):return '['+','.join(map(f,x))+']'
 return str(x)
prefix='''import Mathlib.Data.Fintype.Basic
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
lines=[('tris','List Triple',roles),('labels','List Vec',L),('axes','List Vec',N),('cert','List (List (List Bd))',O),('commonRole','Role',(M[0]&M[1]&M[2]).bit_length()-1),('componentLabels','List (List Three)',[component_labels(m)for m in M])]
Path('SplitControlData.lean').write_text(prefix+''.join(f'def {key} : {ty} := {f(a)}\n' for key,ty,a in lines)+'\nend ThreeLine\n')
