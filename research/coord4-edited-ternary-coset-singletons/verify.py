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

def random_controls():
    assert 7**1000 < 3**861 * 2**1444
    rng=Random(8890641407)
    total=pos=neg=extra=aliases=holes=0
    for trial in range(180):
        d=rng.randrange(2,6); k=rng.randrange(1,min(d,3)+1)
        ambient=list(product(range(3),repeat=d))
        origin=rng.choice(ambient)
        nodes=[rng.choice(ambient) for _ in range(k)]
        host=set()
        for t in product(range(3),repeat=k):
            host.add(tuple((x+sum(a*v[l] for a,v in zip(t,nodes)))%3 for l,x in enumerate(origin)))
        complete=sorted(host)
        B=rng.sample(complete,rng.randrange(max(1,len(complete)//2),len(complete)+1))
        A=rng.sample(ambient,min(len(ambient),rng.randrange(1,20)))
        true={T(a,b) for a in A for b in B}
        invalid={T(a,b) for a in A for b in host-set(B)}-true
        holes+=len(invalid)
        pool=list(product(range(4),repeat=d))
        rng.shuffle(pool)
        if trial%3==0:
            C=list(sorted(invalid))[:23]+[c for c in pool if c not in true][:15]
        else:
            C=rng.sample(pool,min(len(pool),rng.randrange(8,31)))
            C.append(rng.choice(sorted(true)))
            if invalid:C += list(sorted(invalid))[:5]
        aliases+=len(set(C))-len({pi(c) for c in C})
        answer=oracle(A,B,C)
        found=None
        for rep in range(24):
            result=solve(A,B,C,seed=trial*289+rep,batch=5,controls=True)
            extra+=1
            if result:found=result;break
            if not answer:break
        assert bool(found)==answer,(trial,answer)
        if found:
            a,b,c=found;assert a in A and b in B and c in C and T(a,b)==c
        total+=1; pos+=answer; neg+=not answer
    print(f"exact exponent inequality; {total} oracle controls ({pos} YES, {neg} NO), "
          f"{extra} sketch runs, {aliases} projected aliases, {holes} distinct invalid hole outputs")
if __name__=='__main__':random_controls()

def adversarial_controls():
    host=list(product(range(3),repeat=4))
    a=(2,1,0,1); A=[a]
    # A sparse generating set leaves many literal local YES candidates
    # whose corresponding b is not in B.
    leaves=[(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    witness=T(a,leaves[-1]); absent=[T(a,b) for b in host if b not in leaves]
    assert len(absent)==76 and oracle(A,leaves,absent)==False
    for seed in range(20):
        out=solve(A,leaves,absent+[witness],seed,24,True)
        assert out==(a,leaves[-1],witness)
        assert solve(A,leaves,absent,seed,24,True)==None
    # All 81 local predicates pass. A nontrivial selection rate must be used.
    dense=[T(a,b) for b in host]
    assert any(solve(A,host,dense,i,81,True) for i in range(10))
    print("40 single-witness/hole-only controls; dense all-active isolation also passes")

if __name__=='__main__':adversarial_controls()

def period_basis(B,Q0,seed=0):
    """Recover a verified periodic subspace, assuming true periods number at least Q0."""
    B=sorted(set(B)); BS=set(B)
    rng=Random(seed)
    if not B or Q0<1 or Q0>len(B): return None
    zero=(0,)*len(B[0]); valid={zero}; tested=set()
    for _ in range(4*((len(B)+Q0-1)//Q0)*max(1,len(B).bit_length())):
        candidate=sub(rng.choice(B),B[0])
        if candidate in tested:continue
        tested.add(candidate)
        if all(add(x,candidate) in BS for x in BS):valid.add(candidate)
    _,basis=affine_basis([zero]+sorted(valid))
    if 3**len(basis)<Q0:return None
    vectors=[v for _,v in basis]
    offsets=sorted({split(x,basis)[0] for x in BS})
    return vectors,offsets

def union_controls():
    rng=Random(401887)
    d=5; G=[(1,0,0,0,0),(0,1,0,0,0)]
    offsets=[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,0,2),(0,0,2,2,1)]
    U=sorted({add((x,y,0,0,0),z) for z in offsets for x,y in product(range(3),repeat=2)})
    host=(G,offsets)
    assert period_basis(U,9) is not None
    A=list(product(range(3),repeat=d)); tested=0
    for trial in range(32):
        AA=rng.sample(A,24)
        BB=rng.sample(U,27)
        if trial%2: BB+=rng.sample(sorted(set(A)-set(U)),5)
        true={T(a,b) for a in AA for b in BB}
        holes={T(a,b) for a in AA for b in set(U)-set(BB)}-true
        CC=rng.sample(sorted(holes),min(len(holes),45))
        if trial%3: CC.append(rng.choice(sorted(true)))
        answer=oracle(AA,BB,CC)
        seen=any(solve(AA,BB,CC,seed=trial*117+rep,batch=4,controls=True,host=host) for rep in range(24))
        assert seen==answer
        tested+=1
    print(f"{tested} non-affine union-of-cosets controls with holes/extras; verified period discovery")
if __name__=='__main__':union_controls()

def majority_host(B,Q0,H,seed=0):
    """Find a certified nearby periodic host on the structured promise."""
    B=sorted(set(B)); BS=set(B)
    N=len(B)
    if not N or Q0<1:return None
    d=len(B[0]); rng=Random(seed); zero=(0,)*d
    if 8*max(1,d)*H>N:return None
    valid={zero}; tested=set()
    for _ in range(20*((N+Q0-1)//Q0)*max(1,N.bit_length())):
        v=sub(rng.choice(B),rng.choice(B))
        if v in tested:continue
        tested.add(v)
        overlap=sum(add(b,v) in BS for b in B)
        if N-overlap<=H:valid.add(v)
    _,basis=affine_basis([zero]+sorted(valid))
    Q=3**len(basis)
    if Q<Q0:return None
    cosets=defaultdict(int)
    for b in B:cosets[split(b,basis)[0]]+=1
    offsets=sorted(r for r,t in cosets.items() if 2*t>Q)
    delta=sum((Q-t if 2*t>Q else t) for t in cosets.values())
    assert delta<=2*d*H
    if not offsets:return None
    return ([v for _,v in basis],offsets),delta

def approximate_recognition_controls():
    rng=Random(753401)
    d=6; G=[tuple(int(i==j) for j in range(d)) for i in range(4)]
    offsets=[(0,0,0,0,x,y) for x,y in [(0,0),(1,1),(0,2),(2,1),(1,2)]]
    U=sorted({add((*t,0,0),r) for t in product(range(3),repeat=4) for r in offsets})
    extras=sorted(set(product(range(3),repeat=d))-set(U))
    for trial in range(20):
        bad=set(rng.sample(U,2)); B=sorted((set(U)-bad)|set(rng.sample(extras,2)))
        result=majority_host(B,81,4,seed=trial)
        assert result is not None
        (rows,shift),error=result
        _,V=affine_basis([(0,)*d]+rows)
        rebuilt={point(r,t,V) for r in shift for t in product(range(3),repeat=len(V))}
        assert len(rebuilt^set(B))==error<=48
        if trial<3:
            A=rng.sample(U,9)
            C=[T(rng.choice(A),rng.choice(B))]
            C+=rng.sample(sorted(set(product(range(4),repeat=d))-set(C)),15)
            assert any(solve(A,B,C,seed=i,batch=4,controls=True,host=(rows,shift)) for i in range(10))
    print("20 unknown noisy-periodic host reconstructions, three end-to-end recognized-host decisions")
if __name__=='__main__':approximate_recognition_controls()
