"""Check deviation-ten rank-five roots with 30 lows (written argument + C++ replay)."""
from itertools import combinations,combinations_with_replacement
from math import comb
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import Counter
import os

P=Path(__file__).resolve().parent
EXPECTED={(1,3,8,38),(2,1,9,38),(2,2,6,34),(2,2,10,40),(2,3,3,30),(2,3,7,36),
          (2,3,11,42),(2,4,4,32),(2,4,8,38),(3,0,7,34),(3,1,4,30),(3,1,8,36),
          (3,1,12,42),(3,2,5,32),(3,2,9,38),(3,2,13,44),(4,0,6,32),(4,0,10,38)}
def data(V):return ''.join(' '.join(map(str,a))+'\n' for a in V)
def align(Q):
    M=[-8 if x==12 else x for x in Q]
    O={x for x,y in enumerate(M) if (y+8)%3}
    best=None
    for a in range(1,64):
        for b in range(a+1,64):
            if b>=(a^b):continue
            H=[0,a,b,a^b]
            for x in range(1,64):
                if x not in H:H.extend(x^v for v in H[:])
            assert len(H)==64
            c=sum(any(v in O for v in H[i:i+4]) for i in range(0,64,4))
            t=sum(1<<i for i,v in enumerate(H) if Q[v]==12)
            d=c+sum(bool(t>>(j*4)&15) and all(v not in O for v in H[j*4:j*4+4])
                    for j in range(16))
            z=(d,c,tuple(M[v] for v in H),t)
            if best is None or z<best:best=z
    return best[2:]

with TemporaryDirectory() as tmp:
    exe={}
    for k,fn in {'shapes':'144-t8-shapes','gram':'144-t10-gram',
                 'compress':'affine-compress-safe','tag':'144-v-tag-orbits'}.items():
        exe[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{fn}.cpp'),'-o',exe[k]],check=True)
    def call(k,*args,inp=''):
        return run([exe[k],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   stderr=PIPE,check=True).stdout
    base={0,1,2,4,8,16}
    S=call('shapes',32,inp=''.join(
        f'{sum(1<<j for j in base.union(Q))} 0\n'
        for Q in combinations(sorted(set(range(32))-base),4)))
    A=[list(map(int,l.split()[1:])) for l in call('gram',10,0,5,inp=S).splitlines()
       if l.startswith('30 ')]
    assert len(A)==21
    B=[tuple(map(int,l.split())) for l in call('compress',inp=data(A)).splitlines()]
    assert len(B)==1
    Y,_=align(B[0])
    assert Counter(Y)=={-12:4,-8:42,-4:12,0:6}
    X=[i for i,v in enumerate(Y) if v==-8]
    got=set()
    for es,expected in [((0,1,2),14),((3,),52),((4,),258)]:
        A=[]
        for e in es:
            for T in combinations(X,e):
                Q=list(Y)
                for x in T:Q[x]=12
                A.append(Q)
        assert len(A)==sum(comb(42,e) for e in es)
        R=[tuple(map(int,l.split())) for l in call('compress',inp=data(A)).splitlines()]
        assert len(R)==expected
        for Q in R:
            M,T=align(Q)
            for l in call('tag',8,-2,max(es),inp=data([M])+f'{T}\n').splitlines():
                if not l[0].isdigit():continue
                h,b,F,N,weight,c=map(int,l.split())
                assert h+b==T.bit_count() and c>0
                got.add((h+b,F,N,weight))
        print('marked orbits',es,len(R),'cumulative row profiles',len(got),flush=True)
    assert got==EXPECTED
    matched=0
    for R in combinations_with_replacement(sorted(got),3):
        e,f,t,w=map(sum,zip(*R))
        if e>8 or w!=98:continue
        # Among 18 flexible active sites: cost 0 consumes one ten,
        # cost 1 consumes two sixes, cost 2 consumes one, cost 3 none.
        n=18-t
        for a in range(n+1): # cost 1
            b=f-2*a          # cost 2
            c=n-a-b          # cost 3
            if b>=0 and c>=0 and a+2*b+3*c==8-e:matched+=1
    assert matched==0
    print('Zero triples meet the exterior, interior six/ten, and weight budgets.')
