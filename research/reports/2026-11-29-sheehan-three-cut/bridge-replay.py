"""Literal small-graph checks for the path-system bridge arguments."""
from itertools import combinations
from functools import lru_cache

N=15
B={tuple(sorted((a+i,a+(i+1)%5))) for a in range(0,N,5) for i in range(5)}
R=(14,7,9,3,1,6,4,5,8,10,13,0,12,2,11)
def edge(x,y):return (min(x,y),max(x,y))
def es(s,cyc=False):return {edge(x,y) for x,y in zip(s,s[1:]+(s[:1] if cyc else ()))}
@lru_cache(None)
def match(S):
    if not S:return ()
    if len(S)%2:return None
    v=min(S)
    for w in S-{v}:
        e=edge(v,w)
        if e not in B:continue
        m=match(S-{v,w})
        if m is not None:return (e,)+m
    return None

def paths(V,E,s,t):
    if {s,t}-V:return []
    def gen(P,S):
        if not S:
            if P[-1]==t:yield P
            return
        for w in S:
            if (w==t)!=(len(S)==1):continue
            if edge(P[-1],w) in E:yield from gen(P+(w,),S-{w})
    return list(gen((s,),V-{s}))

def cyc(V,E,e):
    a,b=e
    def go(P,S):
        if not S:
            if edge(P[-1],a) in E:yield frozenset(es(P,True))
            return
        for v in S:
            if edge(P[-1],v) in E:yield from go(P+(v,),S-{v})
    return set(go((a,b),V-{a,b}))

def classical(red):
    return any(match(frozenset((red+red)[i:i+k])) is not None
               for i in range(N) for k in range(2,N,2))

def dual():
    assert not es(R,True)&B and not classical(R)
    W=R[4:]+R[:4]
    J1=tuple(W[:2]); K1=tuple(W[2:7])
    J2=tuple(W[7:10]);K2=tuple(W[10:])
    a1,b1=J1[0],J1[-1];a2,b2=J2[0],J2[-1]
    u1,v1=K1[0],K1[-1];u2,v2=K2[0],K2[-1]
    V=frozenset(K1+K2);G=es(K1)|es(K2)
    M=match(V);assert M
    K=G|set(M)
    T=[((u1,v1),(u2,v2)),((u1,u2),(v1,v2)),((u1,v2),(v1,u2))]
    all_paths={(a,b):paths(V,K,a,b) for P in T for a,b in P}
    def pieces(P):
        (a,b),(c,d)=P
        mid=V-{a,b,c,d};M=tuple(mid)
        out=[]
        for z in range(1<<len(M)):
            I=frozenset(M[i] for i in range(len(M)) if z>>i&1)|{a,b}
            out.extend((p,q) for p in paths(I,K,a,b) for q in paths(V-I,K,c,d))
        return out
    counts=[len(pieces(P)) for P in T]
    for j,P in enumerate(T):
        for a,b in P:
            assert (len(all_paths[a,b])+sum(v for k,v in enumerate(counts) if k!=j))%2==0
    opp={(edge(b1,a2),(u2,v2)),(edge(a1,b2),(u1,v1))}
    same={(edge(b1,b2),(v1,v2)),(edge(a1,a2),(u1,u2))}
    op,p=next((e,p) for e,p in sorted(opp) if e in B)
    sa,q=next((e,p) for e,p in sorted(same) if e in B)
    assert op!=sa
    assert (counts[0]+counts[1]+len(all_paths[p])+len(all_paths[q]))%2==0
    assert counts[0]+counts[1]+len(all_paths[p])+len(all_paths[q])>=2
    all_h=cyc(set(R),es(R,True)|B,edge(R[0],R[1]))
    assert len(all_h)>1
    print('dual retained',K1,K2,'omitted',J1,J2,'matching',M)
    print('path-system counts',counts, 'bridge',op,'paths',len(all_paths[p]), 'bridge',sa,'paths',len(all_paths[q]))
    print('105 even windows lack a green matching, all closure parity identities checked')


def odd_bridge():
    assert not classical(R)
    I=(7,9,3,1,6,4,5);J=(8,10,13,0,12,2,11,14)
    assert I+J==R[1:]+R[:1]
    z,w=1,0
    u,v=I[-1],I[0]
    W=frozenset(I);M=match(W-{z});assert M
    H=es(I)|set(M)
    P=[paths(W,H,a,b) for a,b in ((u,v),(u,z),(v,z))]
    assert all(len(T)%2==1 for T in P)
    J0=frozenset(J)
    outer=paths(J0,es(J)|{e for e in B if frozenset(e)<=J0},J[0],w)
    assert edge(z,w) in B and w in J[1:-1] and outer
    alt=P[1][0]+tuple(reversed(outer[0]))
    assert len(set(alt))==N and es(alt,True) <= es(R,True)|B and es(alt,True)!=es(R,True)
    print('odd bridge counts', [len(PQ) for PQ in P], 'new cycle',alt)

if __name__=="__main__":
    dual()
    odd_bridge()
