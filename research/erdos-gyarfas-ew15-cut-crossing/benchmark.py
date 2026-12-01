from pathlib import Path
from itertools import accumulate
from weld_crossing import query
from weld_strong import query as native
import ast
F=[ast.literal_eval(l) for l in Path('CEG.log').read_text().splitlines()]
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[88]));m=9
B=tuple(accumulate((0,)+G[:-1]))
order=tuple(15+a%15 for a in B)
assert len(set(order))==15
P={(a%15,r) for i,(a,r) in enumerate(zip(B,G)) if i!=m}
for i in range(0,len(F),max(1,len(F)//25)):
 K=F[i]
 L=sorted({tuple(sorted(((a+j)%15,r,n) for a,r,n in K)) for j in range(15)}|{tuple(sorted(((j-a-r)%15,r,n) for a,r,n in K)) for j in range(15)})
 Q=next(x for x in L if all((a,r) in P for a,r,_ in x))
 a,x,*_=query(Q); b,y,c,d,e=query(Q,order)
 assert native(Q)==(a,x)
 assert a==b==False
 print(i,len(Q),x,y,c,d,e,flush=True)
