"""Two moved color orbits on the same projected six-cycle: two exact gauge models."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
import sys

V=tuple(range(6))
E=tuple(combinations(V,2))
idx={e:i for i,e in enumerate(E)}
C=V
A=tuple(sorted(tuple(sorted((i,(i+1)%6))) for i in V))
Aset=set(A)
def mask(e):
    return sum(1<<idx[x] for x in e)
AM=mask(A)
P=[p for p in permutations(V) if tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in A))==A]
assert len(P)==12

def pairings(L):
    if not L:
        yield ();return
    u=L[0]
    for v in L[1:]:
        for R in pairings(tuple(x for x in L if x not in (u,v))):
            yield ((u,v),)+R

def im_edge(e,p):
    return tuple(sorted((p[e[0]],p[e[1]])))
def im(VF,p):
    L,F=VF
    return tuple(sorted(p[v] for v in L)),tuple(sorted(im_edge(e,p) for e in F))

def loop_packs():
    yield ((V,()),)
    for L in combinations(V,4):
        S=tuple(v for v in V if v not in L)
        for R in pairings(L):
            yield tuple(sorted(((L,(S,)),(S,R))))
    for Loops in pairings(V):
        options=[[(L,R) for R in pairings(tuple(v for v in V if v not in L))] for L in Loops]
        yield from (tuple(sorted(x)) for x in product(*options))

def skeletons(independent):
    tails=[r for r in pairings(V) if not set(r)&Aset]
    assert len(tails)==4
    initial={e:2 for e in E if e not in Aset}
    raw=set()
    for Q in loop_packs():
        need=initial.copy()
        ok=True
        for L,R in Q:
            for e in R:
                if e not in need:
                    ok=False
                    break
                need[e]-=1
        if not ok or min(need.values())<0:
            continue
        solutions=[]
        if independent:
            for counts in product(range(3),repeat=4):
                if sum(counts)!=7-len(Q):continue
                if all(sum(t for F,t in zip(tails,counts) if e in F)==n for e,n in need.items()):
                    solutions.append(tuple(((),R) for R,r in zip(tails,counts) for _ in range(r)))
        else:
            def fill(n,L,lo):
                if not any(n.values()):
                    solutions.append(tuple(L));return
                for i in range(lo,len(tails)):
                    R=tails[i]
                    if all(n[e] for e in R):
                        for e in R:n[e]-=1
                        fill(n,L+[((),R)],i)
                        for e in R:n[e]+=1
            fill(need,[],0)
        for R in solutions:
            S=tuple(sorted(Q+R))
            assert len(S)==7 and S not in raw
            raw.add(S)
    out=[]
    while raw:
        S=min(raw)
        O={tuple(sorted(im(r,p) for r in S)) for p in P}
        H=[p for p in P if tuple(sorted(im(r,p) for r in S))==S]
        assert O<=raw and len(O)*len(H)==12
        raw-=O
        out.append((S,H))
    assert Counter(tuple(sorted(len(L) for L,F in S if L)) for S,H in out)=={(6,):1,(2,4):2,(2,2,2):7}
    return out

def flip(F):
    return tuple(sorted(tuple(sorted((u^1,v^1))) for u,v in F))
def physical_move(F,p):
    return tuple(sorted(tuple(sorted((2*p[u//2]+u%2,2*p[v//2]+v%2))) for u,v in F))

def machinery(S,root):
    cuts=[(idx[tuple(sorted((root,v)))],mask(e for e in E if v in e)) for v in V if v!=root]
    dup=[mask(F) for (L,F),n in Counter(S).items() if n==2]
    assert all(not (d&AM) for d in dup)
    span=[0]
    for m in [AM]+dup:
        span += [x^m for x in span]
    def gauge(z):
        for j,g in cuts:
            if z>>j&1:z^=g
        return z
    mods={gauge(t) for t in span}
    noncollapse=(len(mods)==len(span))
    def canon(z):
        z=gauge(z)
        return min(z^x for x in mods)
    R={e:[i for i,(_,F) in enumerate(S) if e in F] for e in E}
    assert all(len(L)==(0 if e in Aset else 2) for e,L in R.items())
    def expand(z):
        colors=[]
        for z0 in (z,z^AM):
            bit=[0]*6
            for i in range(5):
                bit[i+1]=bit[i]^(z0>>idx[i,i+1]&1)^1
            a=tuple(sorted(tuple(sorted((2*u+bit[u],2*v+(1^bit[v])))) for u,v in zip(C,C[1:]+C[:1])))
            colors.extend((a,flip(a)))
        for k,(L,F) in enumerate(S):
            c=[(2*u,2*u+1) for u in L]
            for u,v in F:
                bit=(z>>idx[u,v]&1)^(k!=R[u,v][0])
                c.extend(((2*u,2*v+bit),(2*u+1,2*v+(bit^1))))
            colors.append(tuple(sorted(c)))
        assert sorted(e for F in colors for e in F)==list(combinations(range(12),2))
        return tuple(sorted(colors))
    def extract(F):
        fixed=[R for R in F if flip(R)==R]
        moved=[R for R in F if flip(R)!=R]
        assert len(fixed)==7 and len(moved)==4
        assert set(moved)=={flip(R) for R in moved}
        w=min(moved)
        assert {tuple(sorted((u//2,v//2))) for u,v in w}==Aset
        z=0
        for u,v in w:
            z|=((u^v)&1)<<idx[u//2,v//2]
        W=defaultdict(list)
        for Q in fixed:
            L=tuple(sorted(u//2 for u,v in Q if u//2==v//2))
            cross=[(u,v) for u,v in Q if u//2!=v//2]
            pairs=tuple(sorted({(u//2,v//2) for u,v in cross}))
            z0=0
            for u,v in cross:
                z0|=((u^v)&1)<<idx[u//2,v//2]
            W[L,pairs].append(z0)
        assert tuple(sorted(i for i,L in W.items() for _ in L))==S
        accounted=set(A)
        for r in S:
            for e in r[1]:
                if e not in accounted:
                    z|=W[r][0]&(1<<idx[e])
                    accounted.add(e)
        assert accounted==set(E)
        return canon(z)
    D={canon(z) for z in range(1<<15) if all(not(z>>j&1) for j,_ in cuts) and (z&AM).bit_count()%2==0}
    assert len(D)*len(mods)==512
    def abstract(z,p):
        w=0
        for e in E:
            g=im_edge(e,p)
            b=z>>idx[e]&1
            if e not in Aset and im(S[R[e][0]],p)!=S[R[g][0]]:
                b^=1
            w|=b<<idx[g]
        return canon(w)
    return D,expand,extract,abstract,noncollapse

def run(alt,inp=None):
    S0=skeletons(alt)
    if inp is not None:
        ro=defaultdict(list)
        for line in open(inp):
            k,*u=map(int,line.split())
            ro[k].append(tuple(tuple(zip(u[i:i+12:2],u[i+1:i+12:2])) for i in range(0,132,12)))
    total=0
    for k,(S,H) in enumerate(S0):
        D,expand,extract,abstract,noncollapse=machinery(S,2 if alt else 0)
        hist=Counter();free={}
        while D:
            z=min(D)
            if alt:
                F=expand(z)
                O={extract(tuple(physical_move(c,p) for c in F)) for p in H}
            else:
                O={abstract(z,p) for p in H}
            assert O<=D and z in O and len(H)%len(O)==0
            D-=O
            sta=len(H)//len(O)
            hist[sta]+=1
            if sta==1 and noncollapse:
                for y in O:
                    free[y]=z
        nums=len(set(free.values()));total+=nums
        if inp is None:
            for z in sorted(set(free.values())):
                print(k,*(u for F in expand(z) for e in F for u in e))
        else:
            got=[free[extract(F)] for F in ro.pop(k,[])]
            assert len(got)==len(set(got)) and set(got)==set(free.values())
        print(k,tuple(sorted(len(L) for L,F in S if L)),len(H),noncollapse,nums,dict(sorted(hist.items())),file=sys.stderr)
    if inp is not None:
        assert not ro
    print('total',total,file=sys.stderr)
if __name__=='__main__':run(len(sys.argv)>1,sys.argv[1] if len(sys.argv)>1 else None)
