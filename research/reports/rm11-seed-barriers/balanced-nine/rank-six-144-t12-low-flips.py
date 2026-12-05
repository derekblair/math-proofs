"""Exact rank-six weight-144 deviation twelve: one and two flips."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import os

P=Path(__file__).resolve().parent
def active(y): return (y+8)%3!=0
def data(R):return ''.join(' '.join(map(str,x))+'\n' for x in R)
def pure_hyperplanes(Y):
    return sum(all(Y[x] in (-8,4) for x in range(64) if (a&x).bit_count()%2==p)
               for a,p in product(range(1,64),range(2)))
def align(Q):
    Y=[-8 if u==12 else 4 if u==14 else u for u in Q]
    O={i for i,y in enumerate(Y) if active(y)}
    best=None
    for a in range(1,64):
        for b in range(a+1,64):
            if b>=(a^b):continue
            H=[0,a,b,a^b]
            for x in range(1,64):
                if x not in H:H.extend(x^y for y in H[:])
            assert len(H)==64
            c=sum(any(x in O for x in H[j:j+4]) for j in range(0,64,4))
            e=sum(1<<j for j,x in enumerate(H) if Q[x] in (12,14))
            d=c+sum(bool(e>>(4*j)&15) and all(x not in O for x in H[4*j:4*j+4])
                    for j in range(16))
            key=(d,c,tuple(Y[x] for x in H),e)
            if best is None or key<best:best=key
    return best[2:]

EXPECTED={
 (1,4):{},(1,5):{(20,20):154,(24,20):7},(1,6):{},
 (2,4):{(16,16):108,(20,16):12,(24,16):12,(28,28):13,(32,28):3},
 (2,5):{(24,22):75,(28,22):15,(28,28):2},(2,6):{},
}
with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-t8-shapes','gram':'144-gram-shift-fast','compress':'affine-compress-safe',
        'tag':'144-t12-marked-row','join':'144-t8-tag-join',
    }.items():
        E[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{f}.cpp'),'-o',E[k]],check=True)
    def call(k,*args,inp=''):
        return run([E[k],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout
    def collapse(B):
        return [list(map(int,L.split())) for L in call('compress',inp=data(B)).splitlines()]
    def shapes(r,n):
        base=sum(1<<i for i in (0,*[1<<j for j in range(r)]))
        B={base}
        for j in range(r+2,n+1):
            A={s|1<<x for s in B for x in range(1<<r) if not (s>>x&1)}
            B={int(l.split()[0]) for l in call('shapes',1<<r,inp=data((s,0) for s in sorted(A))).splitlines()}
            assert all(s.bit_count()==j for s in B)
        return data((s,0) for s in sorted(B))
    for (w,r),expected in EXPECTED.items():
        n=12-w
        S=shapes(r,n)
        B=defaultdict(list)
        for line in call('gram',12,w,r,inp=S).splitlines():
            m,*Y=map(int,line.split());assert len(Y)==64
            B[m,sum(map(active,Y))].append(Y)
        # Different affine representatives can yield different
        # ordered mean counts, so certify the invariant coarse keys.
        assert B.keys()==expected.keys(),(w,r,B.keys())
        for (m,q),A in sorted(B.items()):
            b=m-q
            if b<6 and all(pure_hyperplanes(Y)>0 for Y in A):
                print(w,r,m,q,'excluded by a pure exterior hyperplane',flush=True)
                continue
            R=collapse(A)
            if (w,r,m,q)==(2,4,24,16):
                assert len(R)==1
                Y,_=align(R[0])
                X=[j for j,y in enumerate(Y) if y in (-8,4)]
                H=[{x for x in range(64) if (x&a).bit_count()%2==p}
                   for a,p in product(range(1,64),range(2))]
                H=[S for S in H if all(Y[x] in (-8,4) for x in S)]
                assert len(H)==1
                Q=[]
                for T in combinations(X,2):
                    if len(H[0].intersection(T))!=2:continue
                    M=list(Y)
                    for x in T:M[x]=12 if M[x]==-8 else 14
                    Q.append(M)
                Z=collapse(Q)
                assert len(Z)==8
                for M in Z:
                    Y,T=align(M)
                    assert call('tag',8,-1,2,inp=data([Y])+f'{T}\n').splitlines()==[
                        'root 1 row 0','joined 0/1']
                print(w,r,m,q,'excluded by no small tagged row',flush=True)
                continue
            D=[align(Y)[0] for Y in R]
            n0=3 if (w,r,m,q) in ((1,5,20,20),(2,4,16,16),(2,4,28,28)) else 1
            assert len(D)==n0
            assert call('join',b,114-m//2-2*w,b//2,inp=data(D)).splitlines()==[
                *[f'root {j} joined 0' for j in range(1,n0+1)],f'joined 0/{n0}']
            print(w,r,m,q,'excluded by exact join',n0,flush=True)
