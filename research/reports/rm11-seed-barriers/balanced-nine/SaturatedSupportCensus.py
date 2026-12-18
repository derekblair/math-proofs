"""Independent XOR-and-peak support census; does not apply orbit or phase filters."""
from collections import defaultdict
from pathlib import Path
from itertools import combinations
from operator import xor
from functools import reduce
from random import Random
from math import comb
import sys

def census(F, k, goal, allowed):
    # Use the left six-point prefix to label each completed support.
    dp = [defaultdict(int) for _ in range(k+1)]
    dp[0][0,0,-1] = 1
    for x, v in enumerate(F):
        if not v:
            continue
        for j in range(k,0,-1):
            for (t,n,g), count in dp[j-1].items():
                u = t ^ x
                h = u % 8 if j == k//2 else g
                dp[j][u,n+(v<0),h] += count
    ans = [0]*8
    for (t,n,g), count in dp[-1].items():
        if t == goal and n in allowed:
            ans[g] += count
    return ans

def brute(F,k,goal,allowed):
    ans = [0]*8
    for S in combinations([x for x,v in enumerate(F) if v],k):
        if reduce(xor,S,0)==goal and sum(F[x]<0 for x in S) in allowed:
            ans[reduce(xor,S[:k//2],0)%8] += 1
    return ans

def walsh(xs):
    return [sum((-v if (x&y).bit_count()%2 else v)
                for x,v in enumerate(xs)) for y in range(len(xs))]

def fourier_total(F,k,goal,allowed):
    # Independent coefficient extraction, without enumerating sorted prefixes.
    def coef(pos,neg,m):
        return sum((-1)**j*comb(neg,j)*comb(pos,m-j)
                   for j in range(max(0,m-pos),min(neg,m)+1))
    acc=0
    for y in range(len(F)):
        pp=pn=np=nn=0
        for x,v in enumerate(F):
            bit=(x&y).bit_count()%2
            if v>0:
                pp+=1-bit
                pn+=bit
            if v<0:
                np+=1-bit
                nn+=bit
        val=sum(coef(pp,pn,k-e)*coef(np,nn,e) for e in allowed)
        acc += (-val if (y&goal).bit_count()%2 else val)
    assert acc%len(F)==0
    return acc//len(F)

rng=Random(461)
for _ in range(120):
    F = [rng.randrange(-1,2) for _ in range(16)]
    k = rng.randint(2,7)
    goal = rng.randrange(16)
    allowed = [i for i in range(k+1) if rng.getrandbits(1)]
    assert census(F,k,goal,allowed)==brute(F,k,goal,allowed)
    assert sum(census(F,k,goal,allowed))==fourier_total(F,k,goal,allowed)
print("direct support controls",120)
root=Path(sys.argv[1])
for line in (root/'stage-1742/recentered.jobs').read_text().splitlines():
    s,r,j,k,w=map(int,line.split())
    if k!=12: continue
    n=1<<r
    a=list(map(int,(root/f'stage-1732/case-{s}-{r}-{j}.base').read_text().split()[1:]))
    F=a[:n]*(128//n)
    A=walsh(F)
    assert A[:n]==a[n:2*n] and sum(v!=0 for v in F)==w
    d=[v-A[0] for v in A]
    assert all(v%2==0 for v in d)
    target=sum(1<<i for i in range(7) if d[1<<i]%4)
    if any(v%4!=2*((target&y).bit_count()%2) for y,v in enumerate(d)):
        print(s,r,j,k,w,"no mod4 character")
        continue
    allowed=[e for e in range(k+1) if abs(A[0]-3*(k-2*e)) in (2,6,10,18)]
    by=census(F,k,target,allowed)
    assert sum(by)==fourier_total(F,k,target,allowed)
    print(s,r,j,k,w,target,','.join(map(str,allowed)),*by,sum(by),flush=True)
