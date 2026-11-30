"""Literal fixed-stem test on the root-isolating ten zero-length shafts."""
from atlas_transport import I, decode, adj
from itertools import product
import sys
from collections import Counter
from functools import cache

E = I[1]

def extract(G,T,L):
    X=adj(G); D=dict(T)
    prescribed=[u for u,t in T if E[t][0]>=2]
    C={prescribed[0]}; W=list(C)
    for u in W:
        for v,j,_ in X[u]:
            if L[j]==0 and v not in C:C.add(v);W.append(v)
    allfixed={i for u in C for _,i,_ in X[u] if L[i]==0}
    outward={(u,v) for u in C for v,i,_ in X[u] if L[i]>0}
    assert len(C)==11 and set(D)&C==set(prescribed) and len(allfixed)==10 and len(outward)==1
    u,v=next(iter(outward))
    return u,{a:tuple(b for b,i,_ in X[a] if not L[i]) for a in C},{a:E[D[a]] for a in prescribed}

def literal(root,graph,L,A=1):
    @cache
    def rec(v,p,c):
        if v in L:
            a,b=L[v]
            return {((x<<(2*(a-2)))^((x^c)<<(2*(b-2)))) for x in (1,2,3) if x!=c}
        l,r=(a for a in graph[v] if a!=p)
        return {s^t for d in (1,2,3) if d!=c for s in rec(l,v,d) for t in rec(r,v,d^c)}
    W=rec(root,-1,A)
    assert all(x^y^z^w==A for u in W for x,y,z,w in [tuple(u>>(2*j)&3 for j in range(4))])
    return W

def key(root,G,L):
    def r(u,p):
        if u in L:return str(L[u])
        return '('+','.join(sorted(r(x,u) for x in G[u] if x!=p))+')'
    return r(root,-1)

if __name__=='__main__':
    tested={}
    for line in open(sys.argv[1]):
        root,G,L=extract(*decode(line))
        for op in (0,1):
            H={u:tuple(v for v in range(2,6) if v not in e) if op else e for u,e in L.items()}
            K=key(root,G,H); V=literal(root,G,H)
            tested[K]=V
    for k in sorted(tested):
        W=tested[k]
        missing=tuple(sorted((i & 63) for i in range(256) if
            1 == (i&3)^(i>>2&3)^(i>>4&3)^(i>>6&3) and i not in W))
        print(k,len(W),'missing reduced',missing)
    print('distribution',Counter(map(len,tested.values())))
