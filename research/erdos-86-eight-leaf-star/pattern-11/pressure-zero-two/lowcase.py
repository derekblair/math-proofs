from component import components,P
from near_origin import nm
import sys
i,j=map(int,sys.argv[1:])
R=[(W,p) for W,p in components(i) if p<=2]
W,p=R[j]
g=[p for p in P if {nm(x,p) for x in W}==set(W)]
base={x for x in W if x.bit_count()==2}
g=[p for p in g if {nm(x,p) for x in base}==base]
print(i,j,8-p,len(W),*W)
print(len(g))
for p in g:print(*p)
