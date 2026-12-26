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
        'shapes':'144-affine-shapes-point','gram':'144-t24-coupled-u-masks','compress':'affine-compress-safe',
        'join':'144-t8-tag-join','weights':'144-v-join-weight-triples',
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
    frontier={4:{(16,16),(20,16)},5:{(16,10),(16,16),(20,16)},
              6:{(16,16),(20,16)}}
    viable=0
    for r in (4,5,6):
        B=defaultdict(list)
        out=call('gram',24,8,r,inp=shapes(r,16))
        for l in out.splitlines():
            if l.startswith(('coupling ','masks ')):continue
            m,*Y=map(int,l.split());B[m,sum(map(active,Y))].append(Y)
        assert B.keys()==frontier[r],(r,B.keys())
        for (m,q),A in sorted(B.items()):
            b=m-q
            R=collapse(A)
            for Y in R:
                pure=sum(1<<x for x,y in enumerate(Y) if y in (-8,4))
                H=[sum(1<<x for x in range(64) if (x&a).bit_count()%2==p)
                   for a,p in product(range(1,64),range(2))]
                H=[S for S in H if not S&~pure]
                if b<6 and H:continue
                if b==6:
                    # For this one orbit, two required pure halfspaces
                    # have no permitted two-tag hitting pattern.
                    assert (r,m,q)==(5,16,10)
                    J=[x for x,y in enumerate(Y) if y in (-8,-2,4)]
                    assert H and not any(all((T&S).bit_count()>=2 for S in H)
                               for k in range(3) for X in combinations(J,k)
                               for T in [sum(1<<x for x in X)])
                    continue
                D,_=align(Y)
                w=120-m//2-16
                if (r,m,q)==(6,16,16):
                    s=call('weights',b,w,b//2,inp=data([D])).splitlines()
                    if s[-1]=='joined 1/1':
                        assert s[0]=='weights 16 40 40'
                        assert Counter(Y)=={-14:16,-6:8,-2:32,2:8}
                        viable+=1
                    else:assert s==['root 1 joined 0','joined 0/1']
                else:
                    assert call('join',b,w,b//2,inp=data([D])).splitlines()==[
                        'root 1 joined 0','joined 0/1']
            print(r,m,q,'mean orbits',len(R),flush=True)
        if r==6:
            assert viable==2
            checked=run(['python3',str(P/'rank-six-144-t24-u-quadratic-parity.py')],
                        input=out,text=True,stdout=PIPE,check=True).stdout.strip()
            assert checked=='masks 1152 solutions 0 weight-compatible pairs 0 max parity affine space 1',checked
            print(checked,flush=True)
