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
 (11,5):{(26,26)},(9,5):{(18,16)},(7,5):{(18,18)},
 (6,4):{(18,4)},(6,5):{(18,16)},(6,6):{(18,16)}, (5,6):{(18,17)}, (4,5):{(18,18)},
}
with TemporaryDirectory() as tmp:
    E={}
    for k,f in {
        'shapes':'144-affine-shapes-up-to24','gram':'144-gram-cached-deletions','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','small':'144-small-spectrum-row',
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
    cases=[(w,r) for w in range(11,7,-1) for r in range((21-w).bit_length(),7)]
    cases.extend([(7,4),(7,5),(7,6),(6,4),(6,5),(6,6),(5,5),(5,6),(4,5),(3,5),(2,5),(1,5),(0,5)])
    for w,r in cases:
        B=defaultdict(list)
        for L in call('gram',22,w,r,inp=shapes(r,22-w)).splitlines():
            m,*Y=map(int,L.split())
            B[m,sum(map(active,Y))].append(Y)
        assert B.keys()==EXPECTED.get((w,r),set()),(w,r,B.keys())
        print(w,r,'scalar pairs',sorted(B),flush=True)
        for (m,q),A in sorted(B.items()):
            b=m-q;weight=119-m//2-2*w
            R=collapse(A)
            for Y in R:
                if (w,r)==(6,4):
                    assert (b,weight)==(14,98)
                    assert Counter(Y)=={-14:15,-10:3,-6:1,-2:45}
                    lines=call('small',b,5,inp=data([Y])).splitlines()
                    assert len(lines)==2 and lines[-1].endswith('accepted 1 distinct 1')
                    assert lines[0].split()==['row','0','0','4']+['0']*64
                    # Some row has <=4 tags, so it is zero. Both others
                    # are nonzero (weight 98 >64), so each has >=6 tags.
                    # The zero row forces >=4 surplus on active sectors.
                    assert (b//3)<5 and 4+2*6>b
                elif b<6 and pure_hyperplanes(Y):
                    continue
                else:
                    D,_=align(Y)
                    assert b<=4 and call('join',b,weight,b//2,inp=data([D])).splitlines()==[
                      'root 1 joined 0','joined 0/1']
            print(w,r,m,q,'excluded in all mean orbits',len(R),flush=True)
    for w in (9,10):
        for r in (4,5,6):
            assert call('gram',24,w,r,inp=shapes(r,24-w))==''
            print(24,w,r,'scalar bank empty',flush=True)
