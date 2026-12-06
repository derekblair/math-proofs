#!/usr/bin/env python3
from itertools import combinations, product
from pathlib import Path
import re,sys

def ms(n):
    return [sum(1<<i for i in c) for c in combinations(range(6),n)]

def roles(l,r,t,x=1,y=1):
    A=[0]*8
    for i in range(6):A[(l>>i&1)+2*(r>>i&1)+4*(t>>i&1)]+=1
    return min(tuple(A[k^a^(2*b)]for k in range(8))for a,b in product(range(x+1),range(y+1)))

s=Path(sys.argv[1]).read_text()
patterns=re.findall(r'^PAT (\d+) (\d+) (\d+)$',s,re.M)
x,y=(1,1) if len(sys.argv)==2 else ((0,1) if sys.argv[2]=="asym" else (0,0))
L=[3,7][x]
n,g={(1,1):(7,217),(0,1):(10,212),(0,0):(16,315)}[(x,y)]
want={roles(L,r,t,x,y)for r,t in product(ms(2+y),ms(4))}
got=[roles(L,int(r),int(t),x,y)for r,t,_ in patterns]
assert set(got)==want and len(got)==len(want)==n
assert sum(int(v)for _,_,v in patterns)==g
print('independent occupancy:',n,'relative placements')
