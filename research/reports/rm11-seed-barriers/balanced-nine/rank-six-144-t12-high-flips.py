"""Exact rank-six weight-144 deviation twelve: three through six flips."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import os

P=Path(__file__).resolve().parent
EXPECTED={
 (3,4):{(24,24):12},(3,5):{},(3,6):{},
 (4,3):{(16,8):14,(20,8):14,(24,8):14,(28,8):14},
 (4,4):{(20,20):6,(24,20):6,(28,20):6},(4,5):{},(4,6):{},
 (5,3):{},(5,4):{},(5,5):{},(5,6):{},
 (6,3):{(24,24):1,(28,24):1,(32,24):1,(36,24):1},
 (6,4):{(36,36):1},(6,5):{},
}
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
        'shapes':'144-t8-shapes','gram':'144-t10-gram','compress':'affine-compress-safe',
        'tag':'144-t12-marked-row','join':'144-t8-tag-join','smallU':'144-t10-small-U',
    }.items():
        E[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{f}.cpp'),'-o',E[k]],check=True)
    def call(i,*args,inp=''):
        return run([E[i],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   stderr=PIPE,check=True).stdout
    def collapse(B):
        return [list(map(int,L.split())) for L in call('compress',inp=data(B)).splitlines()]
    smallU=[l for l in call('smallU',10,2).splitlines() if not l.startswith('k ')]
    assert smallU==['0,8,0,8 1']
    for (w,r),expected in EXPECTED.items():
        n=12-w
        base={0,*[1<<i for i in range(r)]}
        shapes=call('shapes',1<<r,inp=''.join(
            f'{sum(1<<i for i in base.union(S))} 0\n'
            for S in combinations(sorted(set(range(1<<r))-base),n-len(base))))
        B=defaultdict(list)
        for line in call('gram',12,w,r,inp=shapes).splitlines():
            m,*Y=map(int,line.split());assert len(Y)==64
            B[m,sum(map(active,Y))].append(Y)
        assert {x:len(A) for x,A in B.items()}==expected
        for (m,q),A in sorted(B.items()):
            b=m-q
            if (w,r)==(4,3):
                assert all(Counter(Y)=={-12:4,-8:48,-4:4,4:8} and pure_hyperplanes(Y)==7
                           for Y in A)
                assert m<=28
                print(w,r,m,'excluded by the previous seven-plane row atlas',flush=True)
                continue
            if w==6 and m==36:
                vmax={-12:2,-8:6,-4:10,0:10,4:6}
                assert all(sum(vmax[y]**2 for y in Y)<=48*64 for Y in A)
                print(w,r,m,'excluded by sparse U support',flush=True)
                continue
            if b<6 and all(pure_hyperplanes(Y)>0 for Y in A):
                print(w,r,m,'excluded by a pure exterior hyperplane',flush=True)
                continue
            R=collapse(A);assert len(R)==1
            Y,_=align(R[0])
            if w==3:
                assert b==0
                assert call('join',0,114-m//2-2*w,0,inp=data([Y])).splitlines()==[
                    'root 1 joined 0','joined 0/1']
                print(w,r,m,'excluded by exact signed join',flush=True)
                continue
            assert (w,r,m) in ((4,4,28),(6,3,32)) and b==8
            X=[i for i,y in enumerate(Y) if y in (-8,4)]
            Q=[]
            for e in range(3):
                for T in combinations(X,e):
                    M=list(Y)
                    for x in T:M[x]=12 if M[x]==-8 else 14
                    Q.append(M)
            Z=collapse(Q)
            assert len(Z)==(20 if w==4 else 9)
            rows=set()
            for col in Z:
                H,T=align(col)
                for l in call('tag',8,-2,2,inp=data([H])+f'{T}\n').splitlines():
                    if not l[0].isdigit():continue
                    a,c,f,t,v,N=map(int,l.split())
                    assert a+c==T.bit_count() and N>0
                    rows.add((a+c,f,t,v))
            assert rows==(set() if w==4 else {(2,4,6,34)})
            if w==4:
                print(w,r,m,'excluded by no small tagged row',flush=True)
            else:
                # One row requires four sixes on Omega, costing >=2.
                # Every row needs >=2 exterior tags thanks to the pure plane.
                # Thus each uses exactly two tags and all are in the computed class.
                # The twelve required interior sixes exceed the two lows left.
                print(w,r,m,'excluded by four interior sixes per row',flush=True)
