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
 (0,5):{(18,14),(22,14),(22,20),(26,26)},(0,6):{(22,20),(26,26),(26,23)},
 (1,5):{(18,16),(22,22)},(1,6):{(26,25)},
 (2,4):{(18,12),(22,12)},(2,5):{(18,18),(18,12),(22,18),(26,24)},
 (3,4):{(22,20),(26,20)},(3,5):{(22,20),(26,26)},
 (4,4):{(18,16),(22,16)},(4,5):{(22,22)},
 (5,4):{(26,24)},
 (7,4):{(30,28),(34,28)},(7,5):{(34,34)},
}
with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-t8-shapes','gram':'144-t14-gram','compress':'affine-compress-safe',
        'mixed':'144-t14-mixed-pure-join','join':'144-t8-tag-join',
        'smallU':'144-t10-small-U',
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
    hist=[l for l in call('smallU',10,2).splitlines() if not l.startswith('k ')]
    assert hist==['0,8,0,8 1']
    V=defaultdict(set)
    for L in product((-14,-6,2,10),repeat=4):
        y=sum(L)//4
        W=tuple(sorted(abs(sum(x*(-1)**((u&v).bit_count()%2)
                               for u,x in enumerate(L)))//4 for v in (1,2,3)))
        V[y].add((L.count(-6)+L.count(2),W))
    assert all(all(x%4==0 for x in W) for y in (-14,-10,-6,-2,2,6) for k,W in V[y])
    assert V[-14]=={(0,(0,0,0))}
    assert all(V[y]=={(1,(4,4,4)),(2,(0,0,4))} for y in (-10,6))
    for w in range(7,-1,-1):
        n=14-w
        for r in range((n-1).bit_length(),min(6,n-1)+1):
            S=shapes(r,n)
            B=defaultdict(list)
            for line in call('gram',14,w,r,inp=S).splitlines():
                m,*Y=map(int,line.split())
                assert len(Y)==64
                B[m,sum(map(active,Y))].append(Y)
            assert B.keys()==EXPECTED.get((w,r),set()),(w,r,B.keys())
            for (m,q),A in sorted(B.items()):
                b=m-q
                if w==7 and m==34:
                    for Y in A:
                        assert set(Y)<={-14,-10,-6,-2,2,6}
                        Z=[x for x,y in enumerate(Y) if y==-14]
                        P=[(a,p) for a,p in product(range(64),range(2))
                           if all((a&x).bit_count()%2==p for x in Z)]
                        assert P==[(0,0)]
                        assert sum(y in (-10,6) for y in Y)>b
                    print(w,r,m,q,'excluded by sparse U parity',flush=True)
                    continue
                R=collapse(A)
                for Y in R:
                    if b<6 and pure_hyperplanes(Y):
                        continue
                    D,_=align(Y)
                    k='mixed' if (w,r,m,q) in ((0,5,22,14),(2,4,22,12)) else 'join'
                    assert call(k,b,115-m//2-2*w,b//2,inp=data([D])).splitlines()==[
                        'root 1 joined 0','joined 0/1'],(w,r,m,q)
                print(w,r,m,q,'excluded in all mean orbits',len(R),flush=True)
