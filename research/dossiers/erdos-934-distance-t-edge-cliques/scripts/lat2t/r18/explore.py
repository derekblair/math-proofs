from reg8_refine import *
from functools import lru_cache
def L(a,d):
    e=4*a-d
    if e<=0: return 0
    return max((e+1)//2, e-(a*a)//4)
def parts(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for x in range(min(n,mx),0,-1):
        for r in parts(n-x,x): yield (x,)+r
def minL(part,e25):
    # Minimum of sum L(a_i, d_i) over distributions of the e25 V_2-V_5 edges with d_i <= 4 a_i.
    best=None
    def rec(i,rem,acc):
        nonlocal best
        if i==len(part):
            if rem==0 and (best is None or acc<best): best=acc
            return
        for d in range(0,min(rem,4*part[i])+1): rec(i+1,rem-d,acc+L(part[i],d))
    rec(0,e25,0); return best
lams={3:F(3,2),4:F(8,5)}
from collections import Counter
stat=Counter()
for k in (3,4):
    for p in profiles(k):
        if margin(p,lams[k])<0: continue
        ok_parts=[(pt,p['n4']-minL(pt,p['e25'])) for pt in parts(p['n2']) if len(pt)<=15 and minL(pt,p['e25'])<=p['n4']]
        stat[len(ok_parts)]+=1
        if len(ok_parts)>0 and stat[len(ok_parts)]<=2: print(k,{x:p[x] for x in ('n2','n4','n5','n6','e25','T')},ok_parts)
print(stat)
