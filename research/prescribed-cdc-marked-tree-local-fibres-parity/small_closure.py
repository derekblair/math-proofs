from functools import lru_cache
from itertools import product
from collections import Counter
import sys

def pts(f):
    return [i for i in range(16)if f>>i&1]

def permute(i,p):
    return p[i&3]+4*p[i>>2]

@lru_cache(None)
def shapes(f,g):
    out=0
    for x,y in product(pts(f),pts(g)):
        z=permute(x,(0,2,1,3))^permute(y,(0,3,1,2))
        u=permute(z,(0,1,3,2))
        out|=1<<z|1<<u
    return out

@lru_cache(None)
def period(f):
    return any(all(f>>(i^d)&1 and f>>(i^(2*d))&1 for i in pts(f)) for d in [1,4,5])

def merge(a,b,c,d):
    return min(3,a+c,1+b+d),min(3,b+d,1+a+c)

def run():
    tab={(2,1,1,0,0,1),(16,2,0,1,1,0),(1,4,0,1,0,1)}
    while True:
        nxt=set(tab)
        for (f,s,a,b,c,d),(g,t,e,h,i,j) in product(tab,repeat=2):
            q=shapes(f,g)
            if period(q):continue
            nxt.add((q,s|t,*merge(a,b,e,h),*merge(c,d,i,j)))
        print('states',len(nxt),file=sys.stderr,flush=True)
        if nxt==tab:break
        tab=nxt
    fail=0
    for f,s,a,b,c,d in sorted(tab):
        if s==7 and (a>=2 and c>=3 or a>=3 and c>=2):
            counts=Counter(1^i%4^i//4 for i in pts(f))
            if min(counts.values())<3:
                print('FAIL',f,s,a,b,c,d,counts,file=sys.stderr);fail+=1
        print(f,s,a,b,c,d)
    print('failure',fail,file=sys.stderr)
if __name__=='__main__':run()
