from itertools import combinations,product
from fractions import Fraction as R
from math import prod,comb
from collections import deque
def test(q,n,k,p,D):
    sets=list(combinations(range(n),k))
    cells=list(product(range(q),repeat=k)); C={v:i for i,v in enumerate(cells)}
    atoms=list(product(range(q),repeat=n)); na=len(atoms); nc=len(cells)*len(sets)
    unit=len(sets)*len(cells); T=D**n*unit
    s=na+nc;t=s+1; gl=[[] for _ in range(t+1)]
    def add(a,b,c):
        gl[a].append([b,c,len(gl[b])]);gl[b].append([a,0,len(gl[a])-1])
    for i,a in enumerate(atoms):
        wt=prod(p[x] for x in a)*unit
        if not wt:continue
        add(s,i,wt)
        for j,S in enumerate(sets):
            add(i,na+len(cells)*j+C[tuple(a[v] for v in S)],T)
    for i in range(nc):add(na+i,t,D**n)
    out=0
    while out<T:
        level=[-1]*(t+1);level[s]=0; Q=deque([s])
        while Q and level[t]==-1:
            v=Q.popleft()
            for w,c,_ in gl[v]:
                if c and level[w]<0:level[w]=level[v]+1;Q.append(w)
        if level[t]<0:
            return False,out,T, [atoms[i] for i in range(na) if level[i]>=0], [i-na for i in range(na,na+nc) if level[i]>=0]
        pos=[0]*(t+1)
        def dfs(v,c):
            if v==t:return c
            while pos[v]<len(gl[v]):
                e=gl[v][pos[v]];w,d,b=e
                if d and level[w]==level[v]+1:
                    amt=dfs(w,min(c,d))
                    if amt:e[1]-=amt;gl[w][b][1]+=amt;return amt
                pos[v]+=1
            return 0
        while out<T:
            a=dfs(s,T-out)
            if not a:break
            out+=a
    return True,out,T,None,None
def search(q,n,k):
    from math import floor
    from itertools import accumulate
    count=0
    for D in (50,100,250,500,1000,3000):
        raw=[floor(D*(m/q)**(k/n)) for m in range(1,q)]+[D]
        grids=product(*(range(-8,1) for _ in range(q-1)))
        for a in grids:
            C=[0]+[r+x for r,x in zip(raw,a)]+[D]
            p=[y-x for x,y in zip(C,C[1:])]
            if min(p)<1 or p!=sorted(p,reverse=True):continue
            if not all(C[i]**n*q**k<=D**n*i**k for i in range(1,q)):continue
            count+=1
            r=test(q,n,k,p,D)
            if not r[0]:
                print('COUNTER',q,n,k,D,p,r[:3], 'reachable',len(r[3]),len(r[4]),flush=True); raise AssertionError(r[3:])
    print('passes',q,n,k,count,flush=True)
for n in range(3,6):
 for k in range(2,n):
  search(3,n,k)

from random import Random
rng=Random(14581)
pass_ct=fail_ct=0
for q,n,k in [(2,4,2),(3,3,2),(3,4,3),(4,3,2),(5,3,2)]:
    for _ in range(70):
        p=sorted([rng.randint(0,100) for _ in range(q)],reverse=True)
        D=sum(p)
        assert D>0
        expected=all(sum(p[:m])**n*q**k <= D**n*m**k for m in range(1,q))
        assert test(q,n,k,p,D)[0]==expected
        pass_ct+=expected
        fail_ct+=not expected
print(f'{pass_ct} positive and {fail_ct} negative independently generated exact flow comparisons')
