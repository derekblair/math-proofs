#!/usr/bin/env python3
"""Exact finite replay of coset singleton sketches for the one-cell ternary table."""
from collections import defaultdict
from itertools import product
from random import Random

def add(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
def sub(a,b): return tuple((x-y)%3 for x,y in zip(a,b))
def pi(c): return tuple(x%3 for x in c)
def T(a,b): return tuple(3 if x==y==0 else (x+y)%3 for x,y in zip(a,b))

def affine_basis(B):
    origin=B[0]
    basis={}
    for b in B:
        w=sub(b,origin)
        for j,v in sorted(basis.items()):
            w=tuple((x-w[j]*y)%3 for x,y in zip(w,v))
        if not any(w): continue
        j=next(i for i,x in enumerate(w) if x)
        w=tuple(x*w[j]%3 for x in w)
        basis={i:tuple((x-v[j]*y)%3 for x,y in zip(v,w)) for i,v in basis.items()}
        basis[j]=w
    return origin,list(sorted(basis.items()))

def split(x,basis):
    alpha=tuple(x[j] for j,_ in basis)
    r=tuple((x[l]-sum(t*v[l] for t,(_,v) in zip(alpha,basis)))%3 for l in range(len(x)))
    return r,alpha

def point(r,alpha,basis):
    return tuple((x+sum(t*v[l] for t,(_,v) in zip(alpha,basis)))%3 for l,x in enumerate(r))

def plus(P,Q,c=1):
    out=P.copy()
    for m,z in Q.items():
        out[m]=(out.get(m,0)+c*z)%3
        if not out[m]: del out[m]
    return out

def times(P,Q):
    out={}
    for a,x in P.items():
        for b,y in Q.items():
            m=tuple(0 if u+v==0 else 1+(u+v-1)%2 for u,v in zip(a,b))
            out[m]=(out.get(m,0)+x*y)%3
    return {m:v for m,v in out.items() if v}

def upsilon(representative,basis,c,random_weights):
    k=len(basis); zero=(0,)*k
    one={zero:1}
    units=[(0,)*j+(1,)+(0,)*(k-j-1) for j in range(k)]
    defects=[]
    for j,out in enumerate(c):
        forbidden=(0,) if out==0 else (1,2) if out==3 else ()
        h={}
        for v in forbidden:
            lin={zero:(representative[j]-v)%3}
            for u,(_,row) in zip(units,basis): lin[u]=row[j]
            h=plus(h,plus(one,times(lin,lin),-1))
        defects.append(h)
    U=one
    for r in random_weights:
        Q={}
        for x, v in zip(defects,r):
            Q=plus(Q,x,v)
        U=times(U,plus(one,times(Q,Q),-1))
    return U

def index(t): return sum(x*3**i for i,x in enumerate(t))

def tensor_eval(P,k):
    V=[0]*(3**k)
    for t,v in P.items(): V[index(t)]=v
    step=1
    for _ in range(k):
        for x in range(0,len(V),3*step):
            for j in range(x,x+step):
                a,b,c=V[j],V[j+step],V[j+2*step]
                V[j],V[j+step],V[j+2*step]=a,(a+b+c)%3,(a+2*b+c)%3
        step*=3
    return V

def verify(a,c,B):
    b=sub(pi(c),a)
    return b in B and T(a,b)==c

def solve(A,B,C,seed=0,batch=None,controls=False,host=None):
    """Decides with one-sided error; returns an explicit (a,b,c) witness or None."""
    A=sorted(set(A)); B=sorted(set(B)); C=sorted(set(C)); rng=Random(seed)
    if not (A and B and C): return None
    d=len(A[0]); n=max(len(A),len(B),len(C),2)
    batches=defaultdict(list)
    classes=defaultdict(list)
    if host is None:
        origin,basis=affine_basis(B)
        offsets={split(origin,basis)[0]}
        alphabet=n
    else:
        generators,reps=host
        _,basis=affine_basis([(0,)*d]+list(generators))
        offsets={split(y,basis)[0] for y in reps}
        alphabet=3**len(basis)
    k=len(basis); B=set(B)
    if batch is None:
        batch=1
        while batch**1000<alphabet**139: batch+=1
    cids=set(C)
    for b in B:
        if split(b,basis)[0] in offsets: continue
        for a in A:
            c=T(a,b)
            if c in cids:return a,b,c
    for a in A:
        r,alpha=split(a,basis)
        assert point(r,alpha,basis)==a
        classes[r].append((a,index(alpha)))
    for c in C:
        for y in sorted(offsets):
            r,alpha=split(sub(pi(c),y),basis)
            if r in classes:batches[r].append(c)
    hosts=(point(y,t,basis) for y in sorted(offsets) for t in product(range(3),repeat=k))
    corrections=defaultdict(list)
    for missing in hosts:
        if missing in B: continue
        for a in A:
            c=T(a,missing)
            if c in cids: corrections[c,split(a,basis)[0]].append(a)
    ell=0
    while 3**ell<12*batch: ell+=1
    width=max(1,(batch-1).bit_length())
    for r,cs in batches.items():
        vals=classes[r]
        if len(cs)<batch:
            for a,_ in vals:
                for c in cs:
                    if verify(a,c,B):return a,sub(pi(c),a),c
            continue
        for first in range(0,len(cs),batch):
            group=cs[first:first+batch]
            random_weights=[[rng.randrange(3) for _ in range(d)] for _ in range(ell)]
            U=[upsilon(r,basis,c,random_weights) for c in group]
            if controls:
                for j,c in enumerate(group):
                    a_eval=tensor_eval(U[j],k)
                    for alpha in product(range(3),repeat=k):
                        a0=point(r,alpha,basis)
                        violation=[int((out==0 and a0[ix]==0) or (out==3 and a0[ix]!=0))
                                   for ix,out in enumerate(c)]
                        assert a_eval[index(alpha)]==int(all(sum(x*y for x,y in zip(violation,w))%3==0
                                                             for w in random_weights))
            for scale in range(width+2):
                selected=[rng.getrandbits(scale)==0 for _ in group]
                coeffs=[{} for _ in range(width+1)]
                for j,(P,use) in enumerate(zip(U,selected)):
                    if not use: continue
                    coeffs[0]=plus(coeffs[0],P)
                    for bit in range(width):
                        if j>>bit&1: coeffs[bit+1]=plus(coeffs[bit+1],P)
                data=[tensor_eval(P,k) for P in coeffs]
                if controls: raw=[lst.copy() for lst in data]
                for j,c in enumerate(group):
                    if not selected[j]: continue
                    for a in corrections[c,r]:
                        ra,alpha=split(a,basis)
                        assert ra==r
                        i=index(alpha)
                        data[0][i]=(data[0][i]-1)%3
                        for bit in range(width):
                            if j>>bit&1: data[bit+1][i]=(data[bit+1][i]-1)%3
                if controls:
                    plain_eval=[tensor_eval(P,k) for P in U]
                    for a,i in vals:
                        active=[j for j,c in enumerate(group) if selected[j] and plain_eval[j][i]]
                        kept=[j for j in active if not (T(a,sub(pi(group[j]),a))==group[j] and
                                                       sub(pi(group[j]),a) not in B)]
                        assert raw[0][i]==len(active)%3 and data[0][i]==len(kept)%3
                        for bit in range(width):
                            assert data[bit+1][i]==sum(j>>bit&1 for j in kept)%3
                for a,i in vals:
                    if data[0][i]!=1: continue
                    bits=[lst[i] for lst in data[1:]]
                    if 2 in bits: continue
                    j=sum(x<<bit for bit,x in enumerate(bits))
                    if j<len(group) and selected[j] and verify(a,group[j],B):
                        return a,sub(pi(group[j]),a),group[j]
    return None

def oracle(A,B,C):
    C=set(C)
    return any(T(a,b) in C for a in A for b in B)


def flat(points):
    """Return the anchor and RREF basis iff the distinct input points form a flat."""
    points=sorted(set(points))
    if not points:return None
    anchor,basis=affine_basis(points)
    return (anchor,basis) if len(points)==3**len(basis) else None

def enumerate_flat(anchor,basis):
    return {point(anchor,t,basis) for t in product(range(3),repeat=len(basis))}

def negadd(a,b):return tuple((-x-y)%3 for x,y in zip(a,b))

def discover_nonparallel(B,Q0,seed=0,robust=False):
    """Verified flats plus undecided tail; a violated promise is never assumed."""
    B=set(B); residual=set(B); pieces=[]; rng=Random(seed)
    steps=0; robust_accept=0
    while residual:
        a=min(residual)
        F=sorted(x for x in residual if negadd(a,x) in residual)
        FS=set(F)
        steps+=1
        ans=flat(F)
        if ans is None or len(F)<Q0:
            if not robust or len(F)<Q0: break
            dirs={(0,)*len(a)}
            tested=set()
            for _ in range(36*max(1,len(B).bit_length())):
                t=sub(rng.choice(F),a)
                if t in tested:continue
                tested.add(t)
                overlap=sum(add(x,t) in FS for x in F)
                if 2*(len(F)-overlap)<len(F): dirs.add(t)
            _,V=affine_basis(sorted(dirs))
            Q=3**len(V)
            if Q<Q0 or Q>len(residual):break
            trial=enumerate_flat(a,V)
            if not trial<=residual:break
            ans=a,V
            robust_accept+=1
        y,V=ans
        U=enumerate_flat(y,V)
        assert U and U<=residual and len(U)>=Q0
        residual-=U
        pieces.append((y,V,U))
    assert sum(len(x[2]) for x in pieces)+len(residual)==len(B)
    return pieces,residual,dict(steps=steps,robust_accept=robust_accept)

def slow_witness(A,B,C):
    C=set(C)
    for a in A:
        for b in B:
            c=T(a,b)
            if c in C:return a,b,c
    return None

def solve_nonparallel(A,B,C,pieces,seed=0,batch=None,controls=False):
    B=set(B)
    tail=B.copy()
    rng=Random(seed)
    actual=[]
    for y,basis,U in pieces:
        if controls:assert U==enumerate_flat(y,basis)
        actual.append((y,basis,U & B))
        tail-=U
    w=slow_witness(A,tail,C)
    if w:return w
    for y,basis,part in actual:
        host=([v for _,v in basis],[y])
        w=solve(A,part,C,rng.randrange(2**60),batch,controls,host)
        if w:return w
    return None

def one_flat(label,slope,k=2):
    y=tuple(label)+(0,)*(2*k)
    G=[]
    for i in range(k):
        u=tuple(int(i==j) for j in range(k))
        G.append((0,)*len(label)+u+tuple(slope*x%3 for x in u))
    _,basis=affine_basis([(0,)*len(y)]+G)
    return y,basis,enumerate_flat(y,basis)

def assignments(points,pieces):
    mp={}
    for i,(_,_,U) in enumerate(pieces):
        for x in U:
            assert x not in mp
            mp[x]=i
    assert set(mp)==set(points)
    return mp

def controls_nonparallel():
    rng=Random(693080286)
    clean=[one_flat(t,j) for j,t in enumerate([(0,0),(0,1),(1,0)])]
    B=set().union(*(U for _,_,U in clean))
    assert len(B)==27
    assert len({tuple(v for _,v in V) for _,V,U in clean})==3
    owner=assignments(B,clean)
    mixed=0
    for x in B:
        for y in B:
            if x!=y and negadd(x,y) in B and owner[x]!=owner[y]:mixed+=1
    assert mixed==0
    D,tail,report=discover_nonparallel(B,9,robust=False)
    assert not tail and {frozenset(p[2]) for p in D}=={frozenset(p[2]) for p in clean}
    assert report["robust_accept"]==0

    noisy=[one_flat((j,),j) for j in range(3)]
    B2=set().union(*(x[2] for x in noisy))
    owner=assignments(B2,noisy)
    totals=[sum(negadd(x,y) in B2 and owner[x]!=owner[y] for y in B2) for x in B2]
    assert totals==[2]*27  # 54 literal directed transversal completions.
    assert discover_nonparallel(B2,9,robust=False)[1]==B2
    for seed in range(14):
        pieces,rem,rep=discover_nonparallel(B2,9,seed,robust=True)
        assert not rem and {frozenset(p[2]) for p in pieces}=={frozenset(p[2]) for p in noisy}
        assert rep["robust_accept"]==1

    groups=[(B,D),(B2,discover_nonparallel(B2,9,11,True)[0])]
    cases=0
    for BB,PP in groups:
        d=len(next(iter(BB)))
        ambient=list(product(range(3),repeat=d))
        for i in range(40):
            A=rng.sample(ambient,12)
            forbidden={T(a,b) for a in A for b in BB}
            C=[]
            while len(C)<24:
                c=tuple(rng.randrange(4) for _ in range(d))
                if c not in forbidden:C.append(c)
            if i%2:C.append(T(rng.choice(A),rng.choice(sorted(BB))))
            truth=slow_witness(A,BB,C)
            results=[solve_nonparallel(A,BB,C,PP,j+i*831,batch=4,controls=True) for j in range(4)]
            assert any(results)==bool(truth),i
            for w in results:
                if w:
                    a,b,c=w
                    assert a in A and b in BB and c in C and T(a,b)==c
            cases+=1

    overlapping=[one_flat((0,),0),one_flat((0,),1),one_flat((1,),2)]
    shared=overlapping[0][2] & overlapping[1][2]
    assert len(shared)==1
    extra=(2,0,1,0,1)
    B3=(set().union(*(p[2] for p in overlapping))-shared)|{extra}
    for i in range(20):
        ambient=list(product(range(3),repeat=5))
        A=rng.sample(ambient,9)
        bad={T(a,b) for a in A for b in shared}
        true={T(a,b) for a in A for b in B3}
        C=sorted(bad-true)
        if i%2:C.append(T(A[0],extra if i%4==1 else rng.choice(sorted(B3-{extra}))))
        reference=slow_witness(A,B3,C)
        test=any(solve_nonparallel(A,B3,C,overlapping,j+i*293,batch=3,controls=True) for j in range(8))
        assert test==bool(reference)

    # False promise: one exact flat is recovered, then a too-small tail remains.
    tailpoint=(1,1,2,1,0,1)
    B4=set(clean[0][2])|{tailpoint}
    first,rem,rep=discover_nonparallel(B4,9,seed=0,robust=False)
    assert len(first)==1 and rem=={tailpoint}
    A=[(1,0,2,0,1,2)]
    yes=[T(A[0],tailpoint)]
    no=[(3,0,1,2,0,1)]
    assert solve_nonparallel(A,B4,yes,first,batch=2,controls=True)==(A[0],tailpoint,yes[0])
    assert solve_nonparallel(A,B4,no,first,batch=2,controls=True) is None
    print("nonparallel replay: 80 literal YES/NO oracle instances; three distinct cap-labeled directions")
    print("sparse transversals: 54 directed completions, 14 verified recoveries")
    print("overlapping host: 20 oracle instances with a doubly counted hole and an extra")
    print("false promise: verified partial decomposition and both tail-only YES / genuine NO fallbacks")

if __name__=='__main__':controls_nonparallel()
