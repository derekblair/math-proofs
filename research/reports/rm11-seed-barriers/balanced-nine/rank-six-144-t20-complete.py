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
 (5,4):set(),(5,5):{(20,18)},(5,6):{(20,18)},
 (4,4):{(16,4),(20,4),(16,16),(20,16),(24,16)},
 (4,5):{(16,10),(20,10),(16,16),(20,16),(24,16),(24,22),(28,22)},
 (4,6):{(16,13),(16,16),(20,13),(20,16),(20,19),(24,16),(24,22)},
 (3,5):{(20,20)}, (3,6):{(20,17),(20,20),(24,17),(24,20)},
 (2,5):{(16,12),(20,12),(20,18),(24,18),(24,24)},
 (2,6):{(20,18),(24,18),(24,24)},
 (0,5):{(20,20),(24,20)},(0,6):{(20,20)},(1,5):set(),(1,6):{(16,16),(20,19),(24,19)},
}
with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-affine-shapes-point','gram':'144-gram-cached-deletions','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','tag':'144-t12-marked-row',
        'aut':'144-t12-aut-generators','row':'144-t12-row-dump','mixed':'144-t16-mixed-oriented-join',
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
    def small_marked(Y,b):
        A=sum(1<<x for x,y in enumerate(Y) if active(y))
        P=sum(1<<x for x,y in enumerate(Y) if y in (-8,4))
        M={-8:12,4:14,-2:16}
        J=[x for x,y in enumerate(Y) if y in M]
        cap=b//3
        planes=[(S,not S&~P) for S in H if not S&A and S&P]
        assert cap<=3
        Z=[]
        for e in range(cap+1):
            for T in combinations(J,e):
                L=sum(1<<x for x in T)
                if not all((n:=(S&L).bit_count())>0 and (not pure or n%2==0)
                           for S,pure in planes):continue
                Q=list(Y)
                for x in T:Q[x]=M[Q[x]]
                Z.append(Q)
        reps=collapse(Z)
        for Q in reps:
            Y0=list(Q)
            best=None
            for a in range(1,64):
                for c in range(a+1,64):
                    if c>=a^c:continue
                    F=[0,a,c,a^c]
                    for x in range(1,64):
                        if x not in F:F.extend(x^u for u in F[:])
                    D=tuple({12:-8,14:4,16:-2}.get(Y0[x],Y0[x]) for x in F)
                    T=sum(1<<j for j,x in enumerate(F) if Y0[x] in (12,14,16))
                    k=sum(bool(T>>(4*i)&15) or any(active(v) for v in D[4*i:4*i+4])
                          for i in range(16))
                    if best is None or (k,D,T)<best:best=(k,D,T)
            _,D,T=best
            assert call('tag',b,-2,cap,inp=data([D])+f'{T}\n').splitlines()==[
                'root 1 row 0','joined 0/1'],(b,D,T)
        return len(reps)
    for (w,r),expected in EXPECTED.items():
        B=defaultdict(list)
        for l in call('gram',20,w,r,inp=shapes(r,20-w)).splitlines():
            m,*Y=map(int,l.split());assert len(Y)==64
            B[m,sum(map(active,Y))].append(Y)
        assert B.keys()==expected,(w,r,B.keys())
        print(w,r,'scalar pairs',sorted(B),flush=True)
        for (m,q),A in sorted(B.items()):
            b=m-q
            R=collapse(A)
            for Y in R:
                if (w,r,m,q) in ((4,6,24,16),(2,6,24,18),(1,6,24,19)):
                    mixed=run(['python3',str(P/'rank-six-144-t16-mixed-replay.py'),
                        str(b),str(118-m//2-2*w),str(b//2),E['compress'],E['aut'],E['row'],E['mixed']],
                        input=data([Y]),text=True,stdout=PIPE,check=True).stdout
                    assert mixed.splitlines()[-1].endswith('triples 0') or mixed.splitlines()[-1].endswith('survivors 0')
                    continue
                if (w,r,q)==(4,4,4):
                    Z=[i for i,y in enumerate(Y) if y==-4]
                    assert len(Z)==4 and Z[0]^Z[1]^Z[2]^Z[3]==0
                    assert all(y in (-4,-8,4) for y in Y)
                    if m==20:
                        C=[-4]*4+[-8]*60
                        T=sum(1<<(4*x) for x in [1,2,4,8,15])
                        assert call('tag',16,-2,5,inp=data([C])+f'{T}\n').splitlines()==[
                          'root 1 row 0','joined 0/1']
                    else:assert m==16
                    continue
                pure=sum(1<<x for x,y in enumerate(Y) if y in (-8,4))
                F=[S for S in H if not S&~pure]
                # A pure plane requires >=2 tags in each row. If there
                # are three planes and every point meets at most two,
                # each row requires >=3 tags.
                if F and b<6:
                    continue
                if len(F)==3 and F[0]&F[1]&F[2]==0 and b<9:
                    continue
                if b>4:
                    n=small_marked(Y,b)
                    print(w,r,m,q,'marked orbits excluded',n,flush=True)
                    continue
                D,_=align(Y)
                assert b<=4 and call('join',b,118-m//2-2*w,b//2,inp=data([D])).splitlines()==[
                    'root 1 joined 0','joined 0/1'],(w,r,m,q)
            print(w,r,m,q,'excluded in all mean orbits',len(R),flush=True)
