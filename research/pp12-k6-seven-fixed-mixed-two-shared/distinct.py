"""Rank-eight affine model and independent literal physical action for distinct f7 supports."""
from equal import E,V,idx,mask,im_edge,im,pairings,loop_packs,flip,physical_move
from collections import Counter,defaultdict
from itertools import permutations
import sys

A,B=1880,int(sys.argv[1])
assert B in (5905,6354,28707)
SUP=(A,B)
def moved(m,p):
    return mask(im_edge(e,p) for j,e in enumerate(E) if m>>j&1)
GROUP=[]
for p in permutations(V):
    R=tuple(moved(x,p) for x in SUP)
    if set(R)==set(SUP):GROUP.append((p,R!=(A,B)))
assert len(GROUP)=={5905:4,6354:2,28707:12}[B] and all(not x for p,x in GROUP)
def cycles(m):
    adjacency={v:set() for v in V}
    for j,(u,v) in enumerate(E):
        if m>>j&1:adjacency[u].add(v);adjacency[v].add(u)
    assert all(len(n)==2 for n in adjacency.values())
    unused=set(V); C=[]
    while unused:
        w=min(unused);path=[w]
        while (N:=adjacency[path[-1]]-set(path)):
            path.append(min(N))
        assert w in adjacency[path[-1]]
        C.append(tuple(path));unused-=set(path)
    return tuple(C)
CY=tuple(cycles(m)for m in SUP)
assert tuple(map(len,CY))==(1,2)
SUC=tuple({u:v for C in cs for u,v in zip(C,C[1:]+C[:1])}for cs in CY)
ED=tuple(tuple((u,v) for C in cs for u,v in zip(C,C[1:]+C[:1]))for cs in CY)
CM=tuple(tuple(mask(tuple(sorted((u,v)))for u,v in zip(C,C[1:]+C[:1]))for C in cs)for cs in CY)
ROOT=tuple(tuple(C[0] for C in cs) for cs in CY)
assert [list(map(len,cs)) for cs in CY]==[[6],[3,3]]
CAP={e:2-(A>>j&1)-(B>>j&1)for j,e in enumerate(E)}
TAIL=tuple(F for F in pairings(V)if all(CAP[e]for e in F))
assert len(TAIL)>0

def skeletons(alt):
    raw=set()
    for Q in loop_packs():
        need=CAP.copy()
        for L,R in Q:
            for e in R:need[e]-=1
        if min(need.values())<0:continue
        solutions=[]
        if alt:
            def mult(ix,X):
                if ix==len(TAIL):
                    if not any(need.values()):solutions.append(tuple(X))
                    return
                F=TAIL[ix]
                t=min(need[e]for e in F)
                for n in range(t+1):
                    for e in F:need[e]-=n
                    mult(ix+1,X+[((),F)]*n)
                    for e in F:need[e]+=n
            mult(0,[])
        else:
            def fill(X,lo):
                if not any(need.values()):solutions.append(tuple(X));return
                for i in range(lo,len(TAIL)):
                    F=TAIL[i]
                    if all(need[e] for e in F):
                        for e in F:need[e]-=1
                        fill(X+[((),F)],i)
                        for e in F:need[e]+=1
            fill([],0)
        for X in solutions:
            S=tuple(sorted(Q+X)); assert len(S)==7 and S not in raw
            raw.add(S)
    nraw=len(raw)
    typ=[]
    while raw:
        S=min(raw)
        H=[(p,swap) for p,swap in GROUP if tuple(sorted(im(c,p)for c in S))==S]
        O={tuple(sorted(im(c,p) for c in S))for p,swap in GROUP}
        assert O<=raw and len(O)*len(H)==len(GROUP)
        raw-=O;typ.append((S,H))
    print('residual',nraw,len(typ),'loop profiles',sorted(Counter(tuple(sorted(len(L)for L,F in S if L))for S,H in typ).items()),file=sys.stderr)
    return typ

def machinery(S,root):
    cut=[]
    for v in V:
        if v==root:continue
        x=mask(e for e in E if v in e)
        if v in ROOT[1]:x|=1<<15
        cut.append((idx[tuple(sorted((v,root)))],x))
    dup=[mask(F)for (L,F),n in Counter(S).items() if n==2]
    assert all(not x&(A|B) for x in dup)
    assert all(not x&y for j,x in enumerate(dup)for y in dup[:j])
    spans=[0]
    for x in dup:spans+=[u^x for u in spans]
    def gauge(z):
        for k,g in cut:
            if z>>k&1:z^=g
        return z
    mods={gauge(x)for x in spans}
    assert len(mods)==len(spans)
    def canon(z):
        z=gauge(z)
        return min(z^x for x in mods)
    O={e:[i for i,(L,F)in enumerate(S) if e in F] for e in E}
    assert {e:len(v)for e,v in O.items()}==CAP
    complement=(0,A&B)
    D=set()
    for z in range(1<<15):
        if any(z>>k&1 for k,_ in cut):continue
        if any(((z^complement[i])&m).bit_count()%2!=m.bit_count()%2 for i,L in enumerate(CM)for m in L):continue
        for f in range(2):D.add(canon(z|(f<<15)))
    assert len(D)*len(mods)==256
    def bits(z,i):
        E0=z^complement[i];b={}
        for j,C in enumerate(CY[i]):
            b[C[0]]=(z>>15&1) if j else 0
            for u,v in zip(C,C[1:]):
                b[v]=b[u]^(E0>>idx[tuple(sorted((u,v)))]&1)^1
        return b
    def expand(z):
        F=[]
        for i in range(2):
            t=bits(z,i)
            R=tuple(sorted(tuple(sorted((2*u+t[u],2*v+(1^t[v]))))for u,v in ED[i]))
            F.extend((R,flip(R)))
        for i,(L,F0) in enumerate(S):
            R=[(2*u,2*u+1)for u in L]
            for u,v in F0:
                k=idx[u,v]
                q=(z>>k&1)^int(bool((A|B)>>k&1) or i!=O[u,v][0])
                R.extend(((2*u,2*v+q),(2*u+1,2*v+(q^1))))
            F.append(tuple(sorted(R)))
        assert sorted(e for C in F for e in C)==[(u,v)for u in range(12)for v in range(u+1,12)]
        return tuple(sorted(F))
    def abstract(z,p,swap):
        w=0
        for e in E:
            g=im_edge(e,p);i=idx[e];j=idx[g]
            b=z>>i&1
            if swap and (A&B)>>i&1:b^=1
            if not (A|B)>>i&1 and im(S[O[e][0]],p)!=S[O[g][0]]:b^=1
            w|=b<<j
        inv=[p.index(v)for v in V]
        assert not swap
        t=bits(z,1);f=0
        for v in ROOT[1]:
            u=inv[v]
            f^=t[u]^int(p[SUC[1][u]]!=SUC[1][v])
        w|=f<<15
        return canon(w)
    def extract(F):
        fixed=[C for C in F if C==flip(C)]
        movedF=[C for C in F if C!=flip(C)]
        assert len(fixed)==7 and len(movedF)==4 and set(movedF)=={flip(C)for C in movedF}
        groups=defaultdict(list)
        for C in movedF:
            groups[mask({tuple(sorted((u//2,v//2)))for u,v in C})].append(C)
        assert sorted(groups)==list(SUP) and all(len(G)==2 for G in groups.values())
        z=0
        for i,M in enumerate(SUP):
            out={}
            for u,v in groups[M][0]:
                k=idx[u//2,v//2]
                if i==0 or not A>>k&1:z|=((u^v)&1)<<k
                if SUC[i][u//2]==v//2:out[u//2]=u&1
                else:
                    assert SUC[i][v//2]==u//2
                    out[v//2]=v&1
            assert len(out)==6
            if i==1:
                a,b=ROOT[i];z|=(out[a]^out[b])<<15
        W=defaultdict(list)
        for C in fixed:
            L=tuple(sorted(u//2 for u,v in C if u//2==v//2));F0=set();z0=0
            for a,b in C:
                u,v=a//2,b//2
                if u!=v:
                    F0.add((u,v));z0|=((a^b)&1)<<idx[u,v]
            W[L,tuple(sorted(F0))].append(z0)
        assert tuple(sorted(c for c,ws in W.items()for _ in ws))==S
        accounted={e for i,e in enumerate(E) if (A|B)>>i&1}
        for c in S:
            for e in c[1]:
                if e not in accounted:
                    accounted.add(e);z|=W[c][0]&(1<<idx[e])
        return canon(z)
    return D,expand,abstract,extract

def main(inp=None):
    alt=inp is not None;R=defaultdict(list)
    if alt:
        for line in open(inp):
            k,*v=map(int,line.split())
            R[k].append(tuple(tuple(zip(v[i:i+12:2],v[i+1:i+12:2]))for i in range(0,132,12)))
    by=Counter()
    for k,(S,H) in enumerate(skeletons(alt)):
        D,expand,abstract,extract=machinery(S,2 if alt else 0)
        hist=Counter();free={}
        while D:
            z=min(D)
            assert extract(expand(z))==z
            if alt:
                F=expand(z)
                O={extract(tuple(physical_move(c,p)for c in F))for p,swap in H}
            else:
                O={abstract(z,p,swap)for p,swap in H}
            assert O<=D and z in O and len(H)%len(O)==0
            D-=O
            x=len(H)//len(O);hist[x]+=1
            if x==1:
                for y in O:free[y]=z
        n=len(set(free.values()))
        if alt:
            got=[free[extract(F)]for F in R.pop(k,[])]
            assert len(got)==len(set(got)) and set(got)==set(free.values())
        else:
            for z in sorted(set(free.values())):
                print(k,*(v for F in expand(z)for e in F for v in e))
        profile=tuple(sorted(len(L)for L,F in S if L))
        by[profile]+=n
        print(k,profile,len(H),n,dict(sorted(hist.items())),file=sys.stderr)
    assert not R
    print('free',sorted(by.items()),'total',sum(by.values()),file=sys.stderr)
if __name__=='__main__':main(sys.argv[2]if len(sys.argv)>2 else None)
