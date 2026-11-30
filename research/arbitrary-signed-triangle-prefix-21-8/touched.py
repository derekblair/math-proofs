from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from fast import multiply
from verify import chunked,brute,normal

def solve(A,edits,b,s,D):
    if not edits:return [],Counter()
    Q=sorted({u for u,v,d in edits}|{v for u,v,d in edits})
    ix={u:i for i,u in enumerate(Q)}
    edges={}; outside=defaultdict(dict)
    for (u,v),a in A.items():
        if u in ix and v in ix: edges[ix[u],ix[v]]=a
        elif u in ix: outside[v][ix[u]]=a
        elif v in ix: outside[u][ix[v]]=a
    n=len(Q); marks={(ix[u],ix[v]) for u,v,d in edits}
    V=dict.fromkeys(marks,0); H=[]
    for w,L in outside.items():
        if len(L)>D:H.append([L.get(i,0) for i in range(n)])
        else:
            for (u,d),(v,c) in combinations(sorted(L.items()),2):
                if (u,v) in marks:V[u,v]+=d*c
    if H:
        B=multiply(list(zip(*H)),H)
        for u,v in marks:V[u,v]+=B[u][v]
    e=[(ix[u],ix[v],d) for u,v,d in edits]
    out,au=chunked(n,edges,e,b,s,6)
    au.update({'heavy exterior':len(H),'light exterior':len(outside)-len(H)})
    return [z+d*V[u,v]for z,(u,v,d) in zip(out,e)],au

def test():
    rng=Random(0x773c); total=Counter()
    for j in range(130):
        n=rng.randrange(6,14); Q=sorted(rng.sample(range(n),rng.randrange(2,min(7,n-1))))
        pairs=list(combinations(range(n),2)); targets=list(combinations(Q,2))
        def number():return F(rng.randrange(-7,8),rng.randrange(1,7))
        A={e:number()for e in pairs if rng.randrange(5)}
        E=[(*rng.choice(targets),number())for _ in range(rng.randrange(0,30))]
        if j%2:E=normal(A,n,E)
        z,V=solve(A,E,1+rng.randrange(7),1+rng.randrange(4),1+rng.randrange(4))
        assert z==brute(n,A,E)
        total.update(V)
    # Hostile old-only edges, cancellation between outside coordinates,
    # absolute absence plus replacements both inside and across chunks.
    n=7; A={(0,3):1,(1,3):1,(0,4):1,(1,4):-1,(0,5):1,(1,5):2,
             (1,2):1,(0,2):2,(5,6):431,(3,4):-70}
    E=[(0,1,2),(0,2,7),(0,1,-2),(1,2,-5),(0,1,1)]
    z,V=solve(A,E,2,1,1)
    assert z==brute(n,A,E)
    assert V['heavy exterior'] and total['heavy exterior'] and total['light exterior']
    print('PASS touched-set exterior',130,'rational histories',sorted(total.items()),'signed cancellation')
if __name__=='__main__':test()
