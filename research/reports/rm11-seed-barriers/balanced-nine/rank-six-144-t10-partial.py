from collections import defaultdict
import os
from pathlib import Path
from subprocess import run, Popen, PIPE
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent

def omega(Y):
    return sum((y+8)%3!=0 for y in Y)

def align(Y,k,uniform=False):
    O={x for x,y in enumerate(Y) if (y+8)%3}
    seeds=([0,a] for a in range(1,64)) if k==1 else (
        [0,a,b,a^b] for a in range(1,64) for b in range(a+1,64) if b<(a^b))
    B=[]
    for H in seeds:
        base=len(H)
        for x in range(1,64):
            if x not in H:
                H.extend(x^t for t in H[:])
        assert len(set(H))==64
        c=[sum(t in O for t in H[i:i+base]) for i in range(0,64,base)]
        if uniform and any(x not in (0,base) for x in c):
            continue
        B.append((sum(x>0 for x in c),tuple(Y[i] for i in H)))
    return min(B)[1]

def data(bank):
    return ''.join(' '.join(map(str,y))+'\n' for y in bank)

from itertools import combinations, combinations_with_replacement, product
from collections import Counter

EXPECTED={
 (0,4):{(18,16):4,(22,16):4,(26,16):4},
 (0,5):{(22,22):48,(26,22):21,(30,22):21},(0,6):{},
 (1,4):{(26,24):4,(30,24):4},(1,5):{},(1,6):{},
 (2,3):{(18,8):28},(2,4):{(22,20):12},(2,5):{},(2,6):{},
 (3,3):{},(3,4):{(30,28):2},(3,5):{},(3,6):{},
 (4,3):{},(4,4):{},(4,5):{},
 (5,3):{(34,32):4,(38,32):4},(5,4):{},
}

def planes(Y):
    O={x for x,y in enumerate(Y) if (y+8)%3}
    return [Counter(Y[x] for x in range(64) if (x&a).bit_count()%2==p)
            for a in range(1,64) for p in (0,1)
            if all((x&a).bit_count()%2!=p for x in O)]

def mixed(Y):
    assert Counter(tuple(sorted(H.items())) for H in planes(Y))=={
        ((-8,32),):1,((-14,4),(-8,16),(-2,12)):6}
    H=[{x for x in range(1,8) if (a&x).bit_count()%2} for a in range(1,8)]
    K=list(product(range(1,8),(3,5,6,7)))
    Z=Counter()
    for n in range(3,6):
        for B in combinations_with_replacement(K,n):
            z=sum(m.bit_count() for _,m in B)
            if z not in (9,10):continue
            Z[z]+=1
            T=[tuple(sum(bool(m>>b&1) for x,m in B if x in A) for b in range(3)) for A in H]
            if min(T[3])<2 or any(x%2 for x in T[3]):continue
            assert any(min(v)<1 or v.count(1)>1 for v in T)
    assert Z=={9:12481,10:59598}

def root_zero(Y):
    assert Counter(Y)=={-14:10,-10:14,-6:18,-2:22}
    Z=[a for a,y in enumerate(Y) if y==-14]
    assert [(b,p) for b in range(64) for p in range(2)
            if all((a&b).bit_count()%2==p for a in Z)]==[(0,0)]
    U=defaultdict(set)
    for A in (0,1):
        for L in product((-12,-4,4,12) if A else (-8,0,8),repeat=4):
            if sum(L):continue
            W=tuple(sorted(abs(sum(x*(-1)**((u&v).bit_count()%2) for u,x in enumerate(L)))//4
                           for v in (1,2,3)))
            U[A].add((L.count(0),L.count(4)+L.count(-4),W))
    assert U[0]=={(0,0,(0,0,8)),(2,0,(0,4,4)),(4,0,(0,0,0))}
    assert {z for z in U[1] if z[1]<2}=={(0,0,(0,0,12))}
    V=defaultdict(set)
    for L in product((-14,-6,2,10),repeat=4):
        Y0=sum(L)//4
        W=tuple(sorted(abs(sum(x*(-1)**((u&v).bit_count()%2) for u,x in enumerate(L)))//4
                       for v in (1,2,3)))
        V[Y0].add((L.count(-6)+L.count(2),W))
    assert all(all(x%4==0 for x in W) for y in (-14,-10,-6,-2) for k,W in V[y])
    assert V[-14]=={(0,(0,0,0))}
    assert V[-10]=={(1,(4,4,4)),(2,(0,0,4))}

with TemporaryDirectory() as tmp:
    exes={}
    for k,fn in {
        'shapes':'144-t8-shapes','gram':'144-t10-gram','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','old':'t10-r4-orbit','oldrows':'t10-r4-zero-flips-m26',
        'smallU':'144-t10-small-U',
    }.items():
        exes[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{fn}.cpp'),'-o',exes[k]],check=True)
    def call(k,*args,inp=''):
        return run([exes[k],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout
    def collapse(A):
        return [tuple(map(int,s.split())) for s in call('compress',inp=data(A)).splitlines()]
    for (w,r),sizes in EXPECTED.items():
        n=10-w
        basis=[0,*[1<<i for i in range(r)]]
        base=sum(1<<j for j in basis)
        tail=sorted(set(range(1<<r))-set(basis))
        shapes=call('shapes',1<<r,inp=''.join(
            f'{base+sum(1<<j for j in S)} 0\n' for S in combinations(tail,n-r-1)))
        bank=defaultdict(list)
        for line in call('gram',10,w,r,inp=shapes).splitlines():
            m,*Y=map(int,line.split())
            assert len(Y)==64
            bank[m,omega(Y)].append(Y)
        assert {p:len(A) for p,A in bank.items()}==sizes
        for (m,q),A in sorted(bank.items()):
            surplus=m-q
            if surplus<6 and all(Counter({-8:32}) in planes(y) for y in A):
                print(w,r,m,q,'excluded by pure exterior hyperplane',flush=True)
                continue
            if (w,r,m)==(2,3,18):
                mixed(A[0])
                assert len(collapse(A))==1
                print(w,r,m,q,'excluded by mixed exterior hyperplanes',flush=True)
                continue
            if (w,r,m)==(0,4,26):
                old=call('old',0,4)
                assert len(collapse([*A,tuple(map(int,old.split()))]))==1
                t=call('oldrows',inp=old)
                assert t.splitlines()==['2 0 3 36 6144','2 0 6 42 1536','2 1 2 32 24576',
                    '2 1 2 38 15360','2 1 3 34 9216','2 1 3 40 24576','2 1 4 30 9216']
                print(w,r,m,q,'excluded by the transferred single-orbit atlas',flush=True)
                continue
            if (w,r,m)==(5,3,38):
                for y in A:root_zero(y)
                hist=[l for l in call('smallU',10,2).splitlines() if not l.startswith('k ')]
                assert hist==['0,8,0,8 1']
                print(w,r,m,q,'excluded by sparse-U parity',flush=True)
                continue
            if (w,r,m)==(0,5,30):
                print(w,r,m,q,'remaining branch',flush=True)
                continue
            R=[align(Y,2) for Y in collapse(A)]
            k=3 if (w,r,m)==(0,5,22) else 1
            assert len(R)==k
            lines=call('join',surplus,113-m//2-2*w,surplus//2,inp=data(R)).splitlines()
            assert lines==[*[f'root {i} joined 0' for i in range(1,k+1)],f'joined 0/{k}']
            print(w,r,m,q,'excluded by exact join',k,flush=True)
