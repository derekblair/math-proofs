"""Independent literal rooted controls and integer-partition census for paired profiled seats."""
from collections import Counter
from itertools import combinations
from math import comb
import profile_all as a

# Materialize every oriented rooted type through order 9; use distances/degrees
# of the underlying literal rooted adjacency (not the capped leaf recurrence).
by=[[],[()]]
for n in range(2,10):
    pool=[(m,d,t) for m in range(1,n) for t in by[m] for d in (0,1)]
    X=[]
    def step(rem,i,path):
        if rem==0:X.append(tuple(path));return
        for j in range(i,len(pool)):
            m,d,t=pool[j]
            if m>rem:break
            path.append((d,t));step(rem-m,j,path);path.pop()
    step(n-1,0,[])
    assert len(X)==a.R[n]
    by.append(X)
    def leafs(tree):
        degree=[]
        def walk(node,p):
            degree.append(len(node)+(p is not None));v=len(degree)-1
            for d,t in node:walk(t,v)
        walk(tree,None)
        assert len(degree)==n
        return degree.count(1)
    assert Counter(map(leafs,X))==a.Free[n]

@a.lru_cache(None)
def partitions(spend,lower):
    if not spend:return [()]
    return [(b,)+t for b in range(lower,spend+1) for t in partitions(spend-b,b)]

def side(spend,inward):
    groups={}
    for b,x,y,z,c in a.types(inward):
        groups.setdefault(b,[]).append((x,y,z,c))
    ans=[0,0,0]
    for part in partitions(spend,2 if inward else 1):
        # Each positive part denotes one nondefault branch.
        if inward and spend==11 and len(part)==2:continue
        counts=tuple(sorted(Counter(b+int(inward) for b in part).items()))
        N=sum(b*n for b,n in counts)+(12-len(part) if inward else 1)
        jobs=[]
        def job(test,c,i=0):
            if i==len(counts):
                for mode in range(3):
                    used=0
                    for q in sorted(jobs,key=lambda item:-item[1][mode]):
                        used+=q[0]
                        if used+q[1][mode]>N:break
                    else:ans[mode]+=c
                return
            b,n=counts[i]
            G=groups[b]
            def choose(k,rem,w):
                if k==len(G):
                    if not rem:job(test,w,i+1)
                    return
                x,y,z,T=G[k]
                for q in range(rem+1):
                    jobs.extend([(b,(x,y,z))]*q)
                    choose(k+1,rem-q,w*comb(T+q-1,q))
                    if q:del jobs[-q:]
            choose(0,n,c)
        job(False,1)
    return ans
rows=[[I[i]*O[i] for i in range(3)] for e in range(12) for I,O in [(side(e,True),side(11-e,False))]]
assert tuple(map(sum,zip(*rows)))==(2488409,3600507,5577765)
print('All-leaf independent profile control: all orders through 9 literal; 12 weighted partition rows and 3 totals confirmed.')
