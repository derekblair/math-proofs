"""Exact ATSP cost solver using color-compressed core-role choices.

Uses block-additive-core-tsp.py in the same directory for the
transport enumeration only. Run --self-test for literal fixed-color replay.
"""
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import argparse
import importlib.util

_spec = importlib.util.spec_from_file_location(
    'base_transport',Path(__file__).with_name('block-additive-core-tsp.py'))
_transport = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_transport)
stitch = _transport.stitch
_hash_spec = importlib.util.spec_from_file_location(
    'core_hashes',Path(__file__).with_name('core-perfect-hash.py'))
_hashes = importlib.util.module_from_spec(_hash_spec)
_hash_spec.loader.exec_module(_hashes)
exact_k_role_colors = _hashes.exact_k_role_colors


def improve(D,k,c):
    if k not in D or c<D[k]:
        D[k]=c


def normalize(w,core,A,B,Q,row=None,col=None):
    n=len(w)
    U=tuple(sorted(set(core)))
    V=tuple(x for x in range(n) if x not in U)
    if n>1 and len(U)<=len(V):
        raise ValueError('strict majority core required')
    a,b=len(Q),len(Q[0])
    assert a and b and all(len(x)==b for x in Q)
    r=[0]*n if row is None else row
    s=[0]*n if col is None else col
    assert all(0<=A[u]<a and 0<=B[u]<b for u in U)
    W=[[None if x==y else w[x][y]-r[x]-s[y] for y in range(n)] for x in range(n)]
    if any(W[x][y]!=Q[A[x]][B[y]] for x in U for y in U if x!=y):
        raise ValueError('invalid block-additive core table')
    return U,V,W,a,b,sum(r)+sum(s)


def word_profiles(W,V,singles,exits,entrances,buckets,types,a,b):
    """Min residual path-cover cost by flattened (col out×row in) profile.

    Specials in the stream are integer tokens n+color. Exits are implicit.
    """
    n=len(W)
    d=len(exits)
    S=set(n+x for x in singles)
    I=set(n+x for x in entrances)
    stream=(*V,*sorted(S),*sorted(I))
    zero=(0,)*(a*b)
    Ecost={(g,v):min(W[u][v] for u in buckets[g]) for g in exits for v in V}
    Icost={(v,n+g):min(W[v][u] for u in buckets[g]) for g in entrances for v in V}
    Tcost={(v,n+g,w):min(W[v][u]+W[u][w] for u in buckets[g])
           for g in singles for v in V for w in V if v!=w}
    def pair(x,y,rank):
        if x<n:
            if y<n:
                return W[x][y]
            if y in I:
                return Icost[x,y]
            return 0
        if y>=n: return None
        if x in S: return 0
        return None if rank>=d else Ecost[exits[rank],y]
    def tr(x,y,z):
        if y not in S:return 0
        return Tcost.get((x,y,z))
    def go(A,base):
        if len(A)==1:
            x=A[0]
            if x in I:
                if base>=d: return {}
                h=list(zero)
                col=types[exits[base]][1]
                row=types[x-n][0]
                h[col*a+row]=1
                return {((x,),(x,),tuple(h)):0}
            return {((x,),(x,),zero):0}
        half=len(A)//2
        result={}
        for L in combinations(A,half):
            R=tuple(q for q in A if q not in L)
            after=base+sum(q in I for q in L)
            left=go(L,base)
            right=go(R,after)
            for (p,u,h),c in left.items():
                for (v,z,k),e in right.items():
                    g=pair(u[-1],v[0],after)
                    if g is None:continue
                    f=tr(u[-2],u[-1],v[0]) if len(u)==2 else 0
                    if f is None:continue
                    j=tr(u[-1],v[0],v[1]) if len(v)==2 else 0
                    if j is None:continue
                    improve(result,((p+v)[:2],(u+z)[-2:],tuple(x+y for x,y in zip(h,k))),
                            c+e+g+f+j)
        return result
    out={}
    for (p,t,H),x in go(tuple(stream),0).items():
        if p[0]<n and t[-1] in I:
            improve(out,H,x+Ecost[exits[0],p[0]])
    return out


def fixed_color_normalized(U,V,W,a,b,A,B,Q,d,s,color):
    if not V:
        h=[0]*(a*b)
        for u in U:h[B[u]*a+A[u]]+=1
        return stitch(Q,tuple(h),a,b) if d==s==0 else None
    k=2*d+s
    if not (1<=d<=len(V) and 0<=s<=min(len(V)-d,len(U)-2*d)):
        return None
    uBuckets={}
    full=[0]*(a*b)
    for u in U:
        g=color[u]
        if 0<=g<k:uBuckets.setdefault(g,{}).setdefault((A[u],B[u]),[]).append(u)
        full[B[u]*a+A[u]]+=1
    if len(uBuckets)!=k:return None
    optimum=None
    for chosen_types in product(*(list(uBuckets[g]) for g in range(k))):
        h=full.copy()
        for i,j in chosen_types:h[j*a+i]-=1
        assert min(h)>=0
        buckets=[uBuckets[g][t] for g,t in enumerate(chosen_types)]
        for ex in combinations(range(k),d):
            rem=tuple(g for g in range(k) if g not in ex)
            for en in combinations(rem,d):
                si=tuple(g for g in rem if g not in en)
                M=word_profiles(W,V,si,ex,en,buckets,chosen_types,a,b)
                for m,c in M.items():
                    p=stitch(Q,tuple(x+y for x,y in zip(h,m)),a,b)
                    if p is not None and (optimum is None or c+p<optimum):
                        optimum=c+p
    return optimum


def fixed_coloring(w,core,A,B,Q,d,s,color,row=None,col=None):
    if len(w)<=1:return 0 if d==s==0 else None
    U,V,W,a,b,shift=normalize(w,core,A,B,Q,row,col)
    v=fixed_color_normalized(U,V,W,a,b,A,B,Q,d,s,color)
    return None if v is None else v+shift


def literal_subset_color_family(U,k):
    """Slow reference family, one function injective on each k-subset.

    Outside the subset assign color 0 deliberately, so these are nontrivial
    collision cases. Not an efficient perfect hash family.
    """
    for S in combinations(U,k):
        f=dict.fromkeys(U,0)
        f.update({u:i for i,u in enumerate(S)})
        yield f


def solve(w,core,A,B,Q,row=None,col=None,family=exact_k_role_colors):
    if len(w)<=1:return 0
    U,V,W,a,b,shift=normalize(w,core,A,B,Q,row,col)
    if not V:
        return shift+fixed_color_normalized(U,V,W,a,b,A,B,Q,0,0,{})
    best=None
    for d in range(1,len(V)+1):
        for s in range(min(len(V)-d,len(U)-2*d)+1):
            for h in family(U,2*d+s):
                v=fixed_color_normalized(U,V,W,a,b,A,B,Q,d,s,h)
                if v is not None and (best is None or v<best):best=v
    assert best is not None
    return best+shift


def literal_tours(w,core):
    n=len(w)
    V=set(range(n))-set(core)
    D=[]
    for P in permutations(range(1,n)):
        L=(0,*P)
        c=sum(w[L[i]][L[(i+1)%n]] for i in range(n))
        if not V:
            D.append((0,0,(),c));continue
        d=s=0
        S=[]
        for i,u in enumerate(L):
            if u in V:continue
            x,y=L[i-1] in V,L[(i+1)%n] in V
            if x or y:S.append(u)
            if x and y:s+=1
            elif x:d+=1
        D.append((d,s,tuple(S),c))
    return D


def literal_filter(D,d,s,h):
    k=2*d+s
    return min((v for dd,ss,S,v in D if dd==d and ss==s and
                {h[u] for u in S}==set(range(k))),default=None)


def literal_word_profiles(W,V,si,ex,en,buckets,types,a,b):
    """Independent literal stream parser; no recursive seam/boundary calculations."""
    n=len(W)
    singles={n+u:u for u in si}
    entrances={n+u:u for u in en}
    tokens=(*V,*singles,*entrances)
    output={}
    for P in permutations(tokens):
        if P[-1] not in entrances:continue
        rank=left=cost=0
        M=[0]*(a*b)
        good=True
        for i,e in enumerate(P):
            if e not in entrances:continue
            seg=P[left:i];left=i+1
            if not seg or seg[0]>=n or seg[-1]>=n:
                good=False;break
            g=ex[rank];q=entrances[e];rank+=1
            M[types[g][1]*a+types[q][0]]+=1
            cost+=min(W[u][seg[0]] for u in buckets[g])+min(W[seg[-1]][u] for u in buckets[q])
            for j,x in enumerate(seg):
                if x in singles:
                    y,z=seg[j-1],seg[j+1]
                    if y>=n or z>=n:
                        good=False;break
                    cost+=min(W[y][u]+W[u][z] for u in buckets[singles[x]])
                elif j and seg[j-1]<n:
                    cost+=W[seg[j-1]][x]
            if not good:break
        if good:improve(output,tuple(M),cost)
    return output


def self_test():
    rng=Random(0x5943bd)
    tests=families=impossible=word_tests=0
    for m in range(1,5):
        for _ in range(12):
            d=rng.randrange(1,m+1);ss=rng.randrange(m-d+1);k=2*d+ss
            a,b=rng.choice(((2,2),(2,3),(3,2)))
            ty=[(rng.randrange(a),rng.randrange(b)) for _ in range(k)]
            V=tuple(range(m));buckets=[];n=m
            for g in range(k):
                q=rng.randrange(1,4);buckets.append(tuple(range(n,n+q)));n+=q
            W=[[None if x==y else rng.randrange(-2**90,2**90) for y in range(n)] for x in range(n)]
            slots=list(range(k));rng.shuffle(slots)
            ex=tuple(sorted(slots[:d]));en=tuple(sorted(slots[d:2*d]));si=tuple(slots[2*d:])
            out=word_profiles(W,V,si,ex,en,buckets,ty,a,b)
            judge=literal_word_profiles(W,V,si,ex,en,buckets,ty,a,b)
            assert out==judge,(V,si,ex,en,ty,out,judge)
            word_tests+=1
    for n in range(2,9):
        for m in range((n-1)//2+1):
            for j in range(3 if n<=7 else 2):
                U=tuple(sorted(rng.sample(range(n),n-m)))
                a,b=rng.choice(((1,1),(1,2),(2,1),(2,2),(2,3),(3,2)))
                A=rng.choices(range(a),k=n);B=rng.choices(range(b),k=n)
                scale=1<<rng.randrange(1,145)
                Q=[[rng.randrange(-scale,scale) for _ in range(b)] for _ in range(a)]
                row=rng.choices(range(-50,51),k=n);col=rng.choices(range(-50,51),k=n)
                w=[[row[x]+col[y]+Q[A[x]][B[y]] if x in U and y in U else rng.randrange(-scale,scale)
                    for y in range(n)] for x in range(n)]
                D=literal_tours(w,U)
                best=min(g[-1] for g in D)
                if not m:
                    got=fixed_coloring(w,U,A,B,Q,0,0,{},row,col)
                    assert got==literal_filter(D,0,0,{})==best
                    tests+=1
                for d in range(1,m+1):
                    for s in range(min(m-d,len(U)-2*d)+1):
                        for h in literal_subset_color_family(U,2*d+s):
                            got=fixed_coloring(w,U,A,B,Q,d,s,h,row,col)
                            want=literal_filter(D,d,s,h)
                            assert got==want,(n,m,U,a,b,A,B,d,s,h,got,want)
                            tests+=1
                        h=dict(zip(U,rng.choices(range(2*d+s),k=len(U))))
                        got=fixed_coloring(w,U,A,B,Q,d,s,h,row,col)
                        want=literal_filter(D,d,s,h)
                        assert got==want,(n,m,d,s,h,got,want)
                        tests+=1
                        impossible+=want is None
                got=solve(w,U,A,B,Q,row,col)
                assert got==best,(n,m,a,b,U,got,best)
                families+=1
    print(f'{families} family-wide exact optima; {tests} fixed colorings against literal tours; {impossible} infeasible random colorings; {word_tests} full residual profile tables')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test',action='store_true')
    if p.parse_args().self_test:self_test()
    else:p.print_help()
