#!/usr/bin/env python3
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys
P=list(combinations(range(6),2))
C=[[]]+[[(i,j)] for i in range(5) for j in range(5) if abs(i-j)<=1]
C += [[(i,i+1),(i+1,i)] for i in range(4)]
def fiber(f):
    rows=[]
    for k,x in enumerate(f):
        for i in range(64):
            if x>>i&1:
                z=64*k+i
                y=tuple(z>>(2*i)&3 for i in range(5))
                rows.append(y+(1^y[0]^y[1]^y[2]^y[3]^y[4],))
    result=[]
    for i,j in P:
        d=Counter(tuple((z[i]^z[j]) if k==i else z[k] for k in range(6) if k!=j) for z in rows)
        assert max(d.values())<=4
        result.append(d)
    return result
def possible(l,r):
    return sum(1<<(4*k+t-1) for k,(a,b) in enumerate(zip(l,r)) for t in range(1,5)
               if any(x>=t and b[h]>=5-t for h,x in a.items()))
def main():
    seen=set();sizes=Counter()
    for s in Path(sys.argv[1]).read_text().splitlines():
        a,b,t,h,*x=s.split()
        a,b,t=map(int,(a,b,t));h=int(h,16);x=list(map(lambda k:int(k,16),x))
        assert (a,b,t) not in seen;seen.add((a,b,t));sizes[a,b]+=1
        g,f,caps=x[:16],x[16:32],x[32:]
        assert len(caps)==12
        assert all(any(i+j>=4 and u+v>=4 for (i,u),(j,v) in product(C[k],C[l])) for k,l in zip(caps[:6],caps[6:]))
        assert any(x&y for x,y in zip(g,f))
        mask=possible(fiber(g),fiber(f))
        assert mask==h and not (mask>>t&1)
    assert sizes=={(3,5):58,(3,12):58,(3,13):60,(3,7):58,(7,11):60},sizes
    print('singleton-cap eligible negative split witnesses:',dict(sizes))
    print('all full 60-bit fibre threshold menus independently reproduced')
if __name__=='__main__': main()
