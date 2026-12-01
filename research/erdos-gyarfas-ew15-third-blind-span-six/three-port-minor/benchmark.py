from pathlib import Path
from itertools import accumulate
from weld_crossing import query as old,cut_crossing
from weld_minor import query as new
from minor import three_port_minor
from collections import Counter
import ast
def graph(E):
 g={}
 for u,v in E:g.setdefault(u,set()).add(v);g.setdefault(v,set()).add(u)
 return g
# K4, with 31--32--33 triangle and center 30; each center
# edge subdivided at a true port.
E=[(31,32),(32,33),(31,33),(15,30),(16,30),(17,30),(15,31),(16,32),(17,33)]
O=tuple(range(15,30))
assert not cut_crossing(graph(E),O)
assert three_port_minor(graph(E),O)==(15,16,17,30,31,32,33)
assert three_port_minor(graph(E[:-1]),O) is None
print('strict three-port K4-subdivision control PASS; deleted-edge control PASS',flush=True)
F=[ast.literal_eval(l) for l in Path('CEG.log').read_text().splitlines()]
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[88]));m=9
B=tuple(accumulate((0,)+G[:-1]))
order=tuple(15+a%15 for a in B)
assert len(set(order))==15
P={(a%15,r) for i,(a,r) in enumerate(zip(B,G)) if i!=m}
S=Counter()
for i in range(0,len(F),max(1,len(F)//25)):
 K=F[i]
 L=sorted({tuple(sorted(((a+j)%15,r,n) for a,r,n in K)) for j in range(15)}|{tuple(sorted(((j-a-r)%15,r,n) for a,r,n in K)) for j in range(15)})
 Q=next(x for x in L if all((a,r) in P for a,r,_ in x))
 baseline=old(Q,order)
 assert new(Q,order,False)[:5]==baseline
 result=new(Q,order,True)
 assert baseline[0]==result[0]==False
 x,y=baseline[1],result[1]
 S.update({'old':x,'new':y,'seen':result[-2],'chosen':result[-1],'cases':1,
  'wins':int(y<x),'losses':int(y>x)})
 print(i,len(Q),x,y,result[-2],result[-1],flush=True)
print(dict(S),flush=True)
