"""Exact embedding/admissibility check for the union D ∪ tau(D), no dependencies."""
import sys,itertools
from collections import defaultdict,Counter

def data(s,E=15):
    rep=list(range(32));sign=[0]*32
    for i in range(32):
        if (s>>i)&1:
            j=(i+E)%32
            assert rep[j]==j and rep[i]==i and not (s>>j)&1
            rep[j]=i;sign[j]=1
    V=sorted(set(rep)); ind={v:i for i,v in enumerate(V)}
    D=tuple(2*ind[rep[i]]+sign[i] for i in range(32))
    assert len(set(D))==32
    T=tuple(x^1 for x in D)
    A=set(D)
    def edges(P):return {frozenset((a,b)) for a,b in zip(P,P[1:]+P[:1])}
    eD=edges(D);eT=edges(T);G=defaultdict(set)
    for a,b in eD|eT:
        G[a].add(b);G[b].add(a)
    assert set(G)==set(range(2*len(V)))
    # Each vertex common to the two cycles has a common incident edge, cubic.
    assert all(len(G[a]) in [2,3] for a in G)
    J=[i for i,a in enumerate(T) if a in A]
    arcs=[]
    for i,j in zip(J,J[1:]+[J[0]+32]):
        a,b=T[i],T[j%32]
        if j==i+1 and frozenset((a,b)) in eD:
            continue
        arcs.append((a,b))
    ends={u:i for i,e in enumerate(arcs) for u in e}
    assert sum(map(len,arcs))==len(ends)
    assert set(ends)=={u for u in D if len(G[u])==3}
    return D,T,G,arcs,ends

def rim_witness(s):
    D,T,G,arcs,ends=data(s)
    at={x:i for i,x in enumerate(D)}
    k=len(arcs)
    pars=defaultdict(list)
    def par(i,j,b):
        pars[i].append((j,b));pars[j].append((i,b))
    def between(x,a,b):return 0<(x-a)%32<(b-a)%32
    for i,(a,b) in enumerate(arcs):
        for j,(c,d) in enumerate(arcs[:i]):
            if between(at[c],at[a],at[b]) != between(at[d],at[a],at[b]):
                par(i,j,1)
    def rot(x,b):
        i=at[x]
        a,c=D[(i-1)%32], D[(i+1)%32]
        z,=G[x]-{a,c}
        return (a,c,z) if b==0 else (a,z,c)
    def reverse_iso(A,B):
        a,b,c=(x^1 for x in A)
        i=B.index(a)
        return B[(i-1)%3]==b and B[(i-2)%3]==c
    for x in ends:
        i,j=ends[x],ends[x^1]
        b=int(not reverse_iso(rot(x,0),rot(x^1,0)))
        assert all(reverse_iso(rot(x,u),rot(x^1,v))==((u^v)==b)
                   for u,v in itertools.product(range(2),repeat=2))
        par(i,j,b)
    col={}
    comps=[]
    for i in range(k):
        if i in col:continue
        col[i]=0;block=[i]
        for x in block:
            for y,b in pars[x]:
                t=col[x]^b
                if y in col:
                    if col[y]!=t:return False,False,False,len(arcs)
                else:col[y]=t;block.append(y)
        comps.append(block)
    paired=False
    for bits in itertools.product(range(2),repeat=len(comps)):
        cc={i:col[i]^b for C,b in zip(comps,bits) for i in C}
        R={u:rot(u,cc[ends[u]]) if u in ends else tuple(G[u]) for u in G}
        Darts={(u,v) for u in G for v in G[u]}
        faceof={}
        n=0
        while Darts:
            a,b=min(Darts)
            while (a,b) in Darts:
                Darts.remove((a,b));faceof[a,b]=n
                C=R[b]
                a,b=b,C[(C.index(a)+1)%len(C)]
            n+=1
        assert len(G)-sum(map(len,G.values()))//2+n==2
        to={faceof[a,b]:faceof[b^1,a^1] for a,b in faceof}
        if any(a==b for a,b in to.items()):continue
        assert set(to)==set(to.values())
        assert all(to[to[a]]==a for a in to)
        paired=True
    # Above, orientation compatibility implies planarity. Counting plain
    # planarity is done separately in main to also see rejects of that test.
    return True,True,paired,k

def plain(s):
    D,T,G,arcs,ends=data(s)
    at={x:i for i,x in enumerate(D)}
    P=defaultdict(list)
    def between(x,a,b):return 0<(x-a)%32<(b-a)%32
    for i,(a,b) in enumerate(arcs):
        for j,(c,d) in enumerate(arcs[:i]):
            if between(at[c],at[a],at[b]) != between(at[d],at[a],at[b]):
                P[i].append(j);P[j].append(i)
    col={}
    for i in range(len(arcs)):
        if i in col:continue
        col[i]=0;block=[i]
        for x in block:
            for y in P[x]:
                if y in col:
                    if col[y]==col[x]:return False
                else:col[y]=1^col[x];block.append(y)
    return True

if __name__=='__main__':
    row=next(line for line in sys.stdin if line.startswith('masks '))
    S=[int(s,16) for s in row.split()[1:]]
    cls=Counter();out=[]
    for s in S:
        if not plain(s):continue
        cls['planar']+=1
        _,rev,free,a=rim_witness(s)
        if not rev:continue
        cls['reversal']+=1
        if not free:continue
        cls['free']+=1
        out.append((f'{s:x}',s.bit_count(),a))
    print('alignment',sorted(cls.items()))
    assert cls=={'free':132,'planar':132,'reversal':132}
    c=Counter(a//2 for _,_,a in out)
    r=Counter(sum(bool((s>>i)&1 and (s>>(i+16))&1) for i in range(16))
              for s0,_,_ in out for s in [int(s0,16)])
    assert c=={1:11,2:71,3:47,4:3}
    assert r=={0:91,1:37,2:4}
    print('overlap path orbits',sorted(c.items()))
    print('reversed shared edges in quotient',sorted(r.items()))
    print('free-spherical-union',out)
