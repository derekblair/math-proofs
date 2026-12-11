"""Exact staged Farkas replay of signed-coset necessary conditions at d=138."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations,combinations_with_replacement,permutations,product
from math import lcm
from pathlib import Path
import json,sys

MAKE='--make' in sys.argv
FILE=Path(__file__).with_name('radical-distance138-farkas.json')
records=[] if MAKE else json.loads(FILE.read_text())
pos=0
outcomes=Counter()
def cut(stage,A,b):
    global pos
    if MAKE:
        from scipy.optimize import linprog
        y=linprog([0]*len(b),A_ub=[[-x for x in col] for col in A]+[b],
                    b_ub=[0]*len(A)+[-1],bounds=(None,None),method='highs')
        if y.success:
            for den in (32,256,4096,65536):
                f=[Fraction(float(a)).limit_denominator(den) for a in y.x]
                d=lcm(*(z.denominator for z in f))
                w=[int(d*z) for z in f]
                if all(sum(a*c for a,c in zip(x,w))>=0 for x in A) and sum(a*c for a,c in zip(b,w))<0:
                    break
            else: raise AssertionError(('recover exact rational',stage))
            w=[[i,x] for i,x in enumerate(w) if x]
        else:
            assert y.status==2
            w=None
        records.append(w)
    else:
        w=records[pos]
    pos+=1
    if w is not None:
        assert all(len(p)==2 and all(type(x)==int for x in p) and 0<=p[0]<len(b) for p in w)
        assert all(sum(col[i]*y for i,y in w)>=0 for col in A)
        assert sum(b[i]*y for i,y in w)<0
    outcomes[stage,w is not None]+=1
    return w is not None

def had(L):
    return tuple(sum(t*(-1)**((a&x).bit_count()%2) for x,t in enumerate(L)) for a in range(len(L)))
def lift(x):
    return (x+1)%3-1
H64=tuple(tuple((-1)**((a&x).bit_count()%2) for x in range(64)) for a in range(64))

O={0:((0,0),),1:((64,4),),2:((32,-4),),3:((48,-6),(48,12)),
   4:((16,4),(64,-8),*((40,s) for s in (-20,-11,-2,7,16))),
   5:tuple((n,None) for n in (32,44,56)),
   6:tuple((n,None) for n in (24,36,42,48,60)),
   7:tuple((n,None) for n in (28,34,40,43,46,52,64))}
# 8-dimensional sparse census may be used here as a safe superset by
# taking its values divided by four; a six-dimensional instance still
# extends to eight dimensions by using two unused coordinate directions.
V=[]
for u in product((0,1,-1),repeat=4):
    J=had(u);mask=sum((J[a]%3!=0)<<(a-1) for a in range(1,4))
    V.append((1,sum(bool(x) for x in u),*(x*x for x in J),
              *(int(J[a]%3!=0) for a in range(1,4)),
              *(J[a]*lift(J[a]) for a in range(1,4)),
              *(int(mask==i) for i in range(8))))
V=sorted(set(V))

def span(b):
    xs=[0]
    for a in b:xs += [a^x for x in xs]
    return xs

@cache
def flats(sizes,phase_mode=0):
    # Tuples of local coordinates over a common affine image. Nonzero
    # local coordinate maps are required to have full individual rank.
    sizes=tuple(sizes)
    offsets=tuple(sum(sizes[:i]) for i in range(len(sizes)))
    m=sum(sizes)
    buf=[]
    for r in range(max(sizes),min(m,6)+1):
        for piv in combinations(range(m),r):
            non=tuple(j for j in range(m) if j not in piv)
            options=tuple(tuple((1<<k)|u for u in span([1<<j for j in non if j<k])) for k in piv)
            for b in product(*options):
                S=span(b)
                if any(len({x>>k&((1<<d)-1) for x in S})!=1<<d for k,d in zip(offsets,sizes)):continue
                for shift in span([1<<j for j in non]):
                    buf.append(tuple(tuple((y^shift)>>k&((1<<d)-1) for k,d in zip(offsets,sizes)) for y in S))
    return buf

geometry={0:(0,0),16:(2,1),32:(1,1),40:(3,151),48:(2,14),64:(0,1)}
@cache
def joint_support(ns):
    ds=tuple(geometry[x][0] for x in ns)
    vals=set()
    for P in flats(ds):
        scale=64//len(P);v=[0]*8
        for a in P:
            k=sum(((geometry[n][1]>>x)&1)<<j for j,(n,x) in enumerate(zip(ns,a)))
            v[k]+=scale
        vals.add(tuple(v))
    return sorted(vals)

joint_survivors=[]
for ks in combinations_with_replacement(range(9),3):
    if sum(ks)!=8 or ks[1]==0 or ks.count(1)>1:continue
    for profile in product(*(O[k] for k in ks)):
        rhs=[64,118,56,*(144-2*k for k in ks),*(n for n,s in profile),*(s for n,s in profile)]
        idx=[i for i,b in enumerate(rhs) if b is not None]
        A=[tuple(v[i] for i in idx) for v in V]
        b=[rhs[i] for i in idx]
        if cut('moments',A,b):continue
        assert all(n in geometry for n,s in profile)
        for jp in joint_support(tuple(n for n,s in profile)):
            cols=[tuple(v[i] for i in idx)+v[12:] for v in V]
            if not cut('joint',cols,b+list(jp)):joint_survivors.append((ks,profile,jp))

def fibers(kinds,high,jp,third_sign=0):
    # An active shear and a fixed translation of the active variables
    # normalize the base signs & characters of two independent rows.
    # Third phase mode: constant ±1, or a surjective affine bit if zero.
    d=tuple({'Z':0,'P':1,'T':3}[x] for x in kinds)
    varying=kinds[2]!='Z' and third_sign==0
    sizes=d+((1,) if varying else ())
    WB=[]
    for k,hs in zip(kinds,high):
        if k=='T':
            itr=iter(hs)
            WB.append(tuple(4 if x in (0,1,2,4) else next(itr) for x in range(8)))
        else:WB.append((4,4) if k=='P' else ())
    raw=[had(w) if w else (0,) for w in WB]
    RES=[tuple(lift(y) for y in ws) for ws in raw]
    survivors=[]
    for P in flats(sizes):
        n=64//len(P)
        phase=tuple((-1)**z[3] if varying else (third_sign or 1) for z in P)
        Ds=[tuple((phase[i] if a==2 else 1)*RES[a][p[a]] for a in range(3)) for i,p in enumerate(P)]
        counts=[0]*8
        for D in Ds:counts[sum(bool(t)<<a for a,t in enumerate(D))]+=n
        if tuple(counts)!=jp:continue
        means=tuple((a,sym) for a in range(3) if WB[a] for sym in range(1<<d[a]))
        b=[n]*len(P)+[118,56,*(144-2*sum(abs(x)==4 for x in w) for w in WB)]
        for a,sym in means:
            assert raw[a][sym]%(1<<d[a])==0
            b.append(raw[a][sym]//(1<<d[a]))
        cols=[]
        for i,p in enumerate(P):
            for c in (0,1,-1):
                u=tuple(map(lift,had((c,)+Ds[i])))
                F=had(u)
                cols.append(tuple(int(j==i) for j in range(len(P)))+(sum(bool(x) for x in u),)+
                           tuple(x*x for x in F)+
                           tuple((phase[i] if a==2 else 1)*F[a+1] if sym==p[a] else 0 for a,sym in means))
        if not cut('fibers',cols,b):
            survivors.append(P)
    return survivors

TTZ=[]
for ks,p,jp in joint_survivors:
    if ks==(0,4,4):
        assert p==((0,0),(40,-20),(40,-20))
        new=tuple(jp[((i&1)<<1)|((i&2)<<1)|((i&4)>>2)] for i in range(8))
        TTZ.extend(fibers(('T','T','Z'),((-12,)*4,(-12,)*4,()),new))
    elif ks==(2,2,4):
        assert p==((32,-4),(32,-4),(40,-11))
        for hs in sorted(set(permutations((12,-12,-12,-12)))):
            for mode in (1,-1,0):
                assert not fibers(('P','P','T'),((),(),hs),jp,mode)
    else: raise AssertionError((ks,p,jp))
# A ternary-zero third column has exactly sixteen nonzero integer
# entries, all of magnitude three. They can occur only in a both-active
# block, and then precisely in its (weight, C^2)=(3,1) type.
for u in product((0,1,-1),repeat=4):
    c,a,b,j=had(u)
    if j%3:continue
    w=sum(bool(x) for x in u)
    both=bool(a%3) and bool(b%3)
    assert (j!=0)==(both and (w,c*c)==(3,1))
for both in (34,36):
    n1=80-2*both
    n0=both-16
    solutions=[(y,z) for y in range(n1+1) for z in range(n0+1)
               if 2*both+16+4*n1-2*y+4*z==118 and 16+4*y+16*z==56]
    assert not solutions
assert len(TTZ)==19
if MAKE:FILE.write_text(json.dumps(records,separators=(',',':'))+'\n')
assert pos==len(records)
print('Exact replay stage counters:',sorted(outcomes.items()))
print('TTZ profile relaxations:',len(TTZ),Counter(map(len,TTZ)))
print('No integral TTZ totals. Distance 138 is excluded in the anisotropic rank-two case.')
