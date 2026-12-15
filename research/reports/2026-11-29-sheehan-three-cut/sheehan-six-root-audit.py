from itertools import combinations
from collections import Counter

def matches(S):
    if not S:
        yield ()
    else:
        u=S[0]
        for v in S[1:]:
            for rest in matches(tuple(z for z in S if z not in (u,v))):
                yield ((u,v),)+rest

M=list(matches(tuple(range(6))))
E=list(combinations(range(6),2))
def conn(P,Q):
    comps=[{i} for i in range(6)]
    for x,y in P+Q:
        a=next(G for G in comps if x in G); b=next(G for G in comps if y in G)
        if a!=b:
            comps.remove(a);comps.remove(b);comps.append(a|b)
    return len(comps)==1

N=[[conn(p,q) for p in M] for q in M]
mins=Counter()
joint={}
for b,Q in enumerate(M):
    for a,P in enumerate(M):
        if not N[b][a]:continue
        mask=[p for p,x in enumerate(N[b]) if not x]
        assert len(mask)==7
        options=[]
        for bits in range(128):
            active=[a]+[z for i,z in enumerate(mask) if bits>>i&1]
            S={j for q,R in enumerate(M) if sum(N[q][i] for i in active)%2
              for j,e in enumerate(E) if e in R}
            options.append(sum(1<<j for j in S))
            mins[len(S)]+=1
        joint[a,b]=options
assert min(mins)==12
assert all(min((p&q).bit_count() for p in P for q in joint[b,a])>=9
           for (a,b),P in joint.items())
print(len(M),len(joint),dict(sorted(mins.items())),'and at least nine shared edges in every state pair')
ix=next(iter(joint))
print('base pair',M[ix[0]],M[ix[1]])
masks=set(joint[ix]); print('distinct',len(masks))
for s in sorted(masks): print([e for i,e in enumerate(E) if not s>>i&1])
