"""Unfold abstract rank atlas modes to physical mark-graph types.

Input is one or two exact TYPE rows files. If two, compare their independently
generated physical typed keys before normalization. Output literal cores
per type, after expanding the full abstract tag group, then quotienting only
by true mark automorphisms. This does not claim any affine or cut completion.
"""
from itertools import permutations,combinations
import json,sys
from factor import MISSING
from rank_symmetry import tag_maps
ALL=tuple(combinations(range(6),2))
I=[tuple(e for e in ALL if e not in M) for M in MISSING]

def auto(E):
    def fix(p,e):return tuple(sorted(p[j] for j in e))
    A=[tuple(E.index(fix(p,e)) for e in E) for p in permutations(range(6))
       if {fix(p,e) for e in E}==set(E)]
    assert len(A)==8
    return A

def decode(s):
    T=list(map(int,s.split()[1:])); ng=T[0]
    target=T[1:1+3*ng]
    graph=T[1+3*ng:19+3*ng]
    lens=T[19+3*ng:]
    G=[tuple(graph[i:i+2]) for i in range(0,18,2)]
    groups=[target[i:i+3] for i in range(0,len(target),3)]
    untouched=[i for i in range(10) if i not in target]
    tag=[(i,a) for i,a in enumerate(untouched)]
    nxt=10
    for u,(a,b,c) in enumerate(groups,start=len(untouched)):
        if c==-1:
            G.extend(((u,nxt),(u,nxt+1)))
            tag.extend(((nxt,a),(nxt+1,b)));nxt+=2
        else:
            G.extend(((nxt,u2:=nxt+1),(nxt,u3:=nxt+2),(u,nxt),(u,u4:=nxt+3)))
            tag.extend(((u2,a),(u3,b),(u4,c)));nxt+=4
    assert nxt==18
    return G,tag,lens

def adj(G):
    X=[[] for i in range(18)]
    for i,(a,b) in enumerate(G):
        X[a].append((b,i,False));X[b].append((a,i,True))
    return X

def key(G,tag,H,maps):
    T=dict(tag);X=adj(G)
    assert len(G)==17 and sorted(T.values())==list(range(10))
    assert all(len(X[u])==(1 if u in T else 3) for u in range(18))
    def side(a,p):
        if a in T:return 1<<T[a]
        return sum(side(b,a) for b,_,_ in X[a] if b!=p)
    masks=[side(a,b) for a,b in G]
    def pbit(m,p):
        w=sum(1<<p[j] for j in range(10) if m>>j&1)
        return min(w,w^1023)
    return min(tuple(sorted((pbit(m,p),h) for m,h in zip(masks,H))) for p in maps)


def bij_to(E):
    old = I[1]
    out=[None]*10
    for i,e in enumerate(old):
        if e[0]>=2:out[i]=E.index(e)
    for r in (0,1):
        U=[i for i,e in enumerate(old) if r in e]
        V=[i for i,e in enumerate(E) if r in e]
        assert len(U)==len(V)==2
        for u,v in zip(U,V):out[u]=v
    assert set(out)==set(range(10))
    return out

def extract(path):
    return [decode(s) for s in open(path) if s.startswith('TYPE ')]

def main(paths):
    D=[extract(p) for p in paths]
    A=tag_maps(I[1])
    K=set(key(G,T,L,A) for G,T,L in D[0])
    if len(D)==2:
        assert K=={key(G,T,L,A) for G,T,L in D[1]}
    print('abstract rank-negative keys',len(K),file=sys.stderr)
    lookup={}
    for G,T,L in D[0]:
        lookup.setdefault(key(G,T,L,A),(G,T,L))
    for shape,E in zip((3,7),I):
        P=auto(E); Q=bij_to(E); W={}
        for G,T,L in lookup.values():
            for a in A:
                tag=[(u,Q[a[i]]) for u,i in T]
                k=key(G,tag,L,P)
                W.setdefault(k,(G,tag,L))
        print('unfolded physical type',shape,len(W),file=sys.stderr)
        print(json.dumps([shape,list(W.values())],separators=(',',':')))

if __name__=='__main__':
    main(sys.argv[1:])
