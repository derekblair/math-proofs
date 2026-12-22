from pathlib import Path
from itertools import product,combinations
def pts(n):
 return [p for p in product(range(3),repeat=n) if next((x for x in p if x),0)==1]
def add(a,b,e):return tuple((x+e*y)%3 for x,y in zip(a,b))
def norm(a):return tuple(x*next(y for y in a if y)%3 for x in a)
def lines(P):
 return sorted({tuple(sorted((i,j,P.index(norm(add(a,b,1))),P.index(norm(add(a,b,-1))))))for (i,a),(j,b) in combinations(enumerate(P),2)})
def emit(a):
 if isinstance(a,list):return '['+','.join(map(emit,a))+']'
 return str(a)
P=pts(4);A=lines(P);F=pts(3);G=lines(F)
C=[i for i,x in enumerate(P)if (x[0]*x[1]+x[2]*x[2]+x[3]*x[3])%3==0]
# Use literal incidence point indices for the arithmetic profiles, and true field incidence for the 40-point cap.
text='''import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
namespace SubplaneCap
abbrev Pt := Fin 40
abbrev Vec := Fin 3 × Fin 3 × Fin 3 × Fin 3
'''
text+='def points : List Vec := '+emit(P).replace('[','[',1)+'\n'
text=text.replace('def points : List Vec := '+emit(P),'def points : List Vec := ['+','.join('('+','.join(map(str,t))+')' for t in P)+']')
text+='def pgLines : List (List Pt) := '+emit([list(l) for l in A])+'\n'
text+='def cap : List Pt := '+emit(C)+'\n'
text+='def localLines : List (List (Fin 13)) := '+emit([list(l)for l in G])+'\n'
Path('CapData.lean').write_text(text+'end SubplaneCap\n')
