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
 (22,5):{(26,26)},
 (24,5):{(16,12),(20,12),(24,12)},
 (32,4):{(16,16)},(32,5):{(16,16)},(32,6):{(16,16)},
}
with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-affine-shapes-point','gram':'144-gram-tail','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','tag':'144-t12-marked-row','smallU':'144-t10-small-U',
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
    assert [s for s in call('smallU',10,2).splitlines() if not s.startswith('k ')]==['0,8,0,8 1']
    for t in (22,24,26,28,30,32):
        w=t//2
        n=t-w
        for r in range((n-1).bit_length(),min(6,n-1)+1):
            S=shapes(r,n)
            B=defaultdict(list)
            for line in call('gram',t,w,r,inp=S).splitlines():
                m,*Y=map(int,line.split())
                assert len(Y)==64
                B[m,sum(map(active,Y))].append(Y)
            assert B.keys()==EXPECTED.get((t,r),set()),(t,r,B.keys())
            for (m,q),A in sorted(B.items()):
                if (t,m) in ((24,24),(32,16)):
                    # With no deletion and t+m=48, h0+2h2=4.
                    # The small U proof requires a U row with weight <=8.
                    assert t+m==48 and all(set(Y)=={-8,8} for Y in A)
                    vmax=lambda y: 2 if y==8 else 6
                    assert all(sum(vmax(y)**2 for y in Y)<56*64 for Y in A)
                    print(t,r,m,q,'excluded by sparse U support',flush=True)
                    continue
                b=m-q;assert b>=0
                R=collapse(A);assert len(R)==1
                for Y in R:
                    if b<6 and pure_hyperplanes(Y):
                        continue
                    if (t,m,q)==(24,20,12):
                        out,n0=marked(Y,2,8)
                        assert not out
                        print(t,r,m,q,'excluded by marked row atlas',n0,flush=True)
                        continue
                    assert b==0
                    D,_=align(Y)
                    assert call('join',b,108+(t-m)//2-2*w,b//2,inp=data([D])).splitlines()==[
                        'root 1 joined 0','joined 0/1'],(t,r,m,q)
                print(t,r,m,q,'excluded in all mean orbits',len(R),flush=True)
