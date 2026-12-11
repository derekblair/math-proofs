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
 (6,4):{(20,20),(24,20)},
 (6,5):{(16,14),(20,20),(20,14),(24,20),(24,14)},
 (6,6):{(20,20),(28,26)},
 (7,5):{(16,16)},(8,5):{(16,12),(20,12)},(10,5):{(28,28)},
}
with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-affine-shapes-point','gram':'144-t20-gram','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','tag':'144-t12-marked-row',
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
    def marked(Y,cap,b):
        A=[tuple(Y)]
        H=[{x for x in range(64) if (x&v).bit_count()%2==p}
           for v,p in product(range(1,64),range(2))]
        H=[S for S in H if all(Y[x] in (-8,4) for x in S)]
        assert H
        tags=[]
        for e in range(cap+1):
            if e:
                C=set()
                for row in A:
                    for j,y in enumerate(row):
                        if y in (-8,4):
                            Q=list(row);Q[j]=12 if y==-8 else 14;C.add(tuple(Q))
                A=collapse(sorted(C))
            for row in A:
                T={x for x,y in enumerate(row) if y in (12,14)}
                if all((c:=len(S&T))>=2 and c%2==0 for S in H):tags.append(row)
        out=set()
        for row in tags:
            M,T=align(row)
            for l in call('tag',b,-2,cap,inp=data([M])+f'{T}\\n').splitlines():
                if l[0].isdigit():
                    a,c,f,t,w,n=map(int,l.split())
                    assert a+c==T.bit_count() and n>0
                    out.add((a+c,f,t,w))
        return out,len(tags)
    for w in range(10,5,-1):
        n=20-w
        for r in range((n-1).bit_length(),min(6,n-1)+1):
            S=shapes(r,n)
            B=defaultdict(list)
            for line in call('gram',20,w,r,inp=S).splitlines():
                m,*Y=map(int,line.split());assert len(Y)==64
                B[m,sum(map(active,Y))].append(Y)
            assert B.keys()==EXPECTED.get((w,r),set()),(w,r,B.keys())
            for (m,q),A in sorted(B.items()):
                b=m-q
                R=collapse(A)
                for Y in R:
                    if b<6 and pure_hyperplanes(Y):
                        continue
                    if (w,r,m,q) in ((8,5,20,12),(6,5,24,14)):
                        out,orbits=marked(Y,b//3,b)
                        assert not out and orbits==(7 if w==8 else 13)
                        print(w,r,m,q,'excluded by marked row atlas',orbits,flush=True)
                        continue
                    D,_=align(Y)
                    assert call('join',b,118-m//2-2*w,b//2,inp=data([D])).splitlines()==[
                        'root 1 joined 0','joined 0/1'],(w,r,m,q)
                print(w,r,m,q,'excluded in all mean orbits',len(R),flush=True)
