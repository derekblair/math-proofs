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

with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-affine-shapes-up-to24','gram':'144-gram-vector-spectra','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','tag':'144-t12-marked-row','aut':'144-t12-aut-generators',
        'row':'144-t12-row-dump','mixed':'144-t16-mixed-oriented-join',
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
    H={sum(1<<x for x in range(64) if (a&x).bit_count()%2==p)
       for a,p in product(range(1,64),range(2))}
    # Filter m using the already established budget-four/twelve results.
    cases={
      (24,5,5):{(16,16)},(24,5,6):{(16,16)},
      (24,4,5):{(16,8),(16,14)},(24,4,6):{(16,11),(16,14)},
      (24,3,5):set(),(24,3,6):{(16,12),(16,15)},
      (24,2,5):{(16,16)},(24,2,6):{(16,16)},
      (24,1,5):set(),(24,1,6):set(),(24,0,5):set(),
      (26,6,5):set(),(26,6,6):{(18,17)},(26,5,5):set(),(26,5,6):set(),
      (28,7,5):set(),(28,7,6):set(),(28,6,5):{(16,16)},(28,6,6):{(16,16)},
    }
    for (t,w,r),expected in cases.items():
        B=defaultdict(list)
        for L in call('gram',t,w,r,inp=shapes(r,t-w)).splitlines():
            m,*Y=map(int,L.split())
            if m!={24:16,26:18,28:16}[t]:continue
            B[m,sum(map(active,Y))].append(Y)
        assert B.keys()==expected,(t,w,r,B.keys())
        for (m,q),A in sorted(B.items()):
            b=m-q;weight=108+t//2-m//2-2*w
            R=collapse(A)
            for Y in R:
                pure=sum(1<<x for x,y in enumerate(Y) if y in (-8,4))
                F=[S for S in H if not S&~pure]
                if b<6 and F:continue
                if (t,w,r,m,q)==(24,4,5,16,8):
                    J=[x for x in range(64) if pure>>x&1]
                    assert F and not any(all((S&((1<<a)|(1<<b))).bit_count()==2 for S in F)
                                         for a,b in combinations(J,2))
                    continue
                D,_=align(Y)
                assert b<=5 and call('join',b,weight,b//2,inp=data([D])).splitlines()==[
                    'root 1 joined 0','joined 0/1']
            print(t,w,r,m,q,'excluded',len(R),'affine mean orbits',flush=True)
        if not B:print(t,w,r,'filtered scalar bank empty',flush=True)
