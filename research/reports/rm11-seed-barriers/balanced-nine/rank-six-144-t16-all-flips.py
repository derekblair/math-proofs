"""Exact exclusion of eight flips at deviation sixteen, rank six weight 144."""
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
import os
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
from collections import Counter, defaultdict

P=Path(__file__).resolve().parent
G=[[0,a,b,a^b,c,a^c,b^c,a^b^c] for a,b,c in product(range(1,8),repeat=3)
   if b!=a and c not in (a,b,a^b)]
assert len(G)==168
def counts(e,i=0):
    if i==6:
        if e<=8:yield (e,)
    else:
        for x in range(min(8,e)+1):
            for C in counts(e-x,i+1):yield (x,*C)

def tagged(e):
    seen=set()
    for C0 in counts(e):
        C=(0,*C0)
        if C in seen:continue
        if any((s:=sum(C[i] for i in range(1,8) if (i&a).bit_count()%2))<2 or s%2
               for a in range(1,8)):continue
        seen|={tuple(C[L[i]] for i in range(8)) for L in G}
        _,tr=min((prod(comb(7,C[i]-1) if i in tr else comb(8,C[i]) for i in range(1,8)),tr)
                 for tr in combinations([i for i in range(1,8) if C[i]],3)
                 if tr[0]^tr[1]^tr[2])
        A=[list(combinations(range(1,8) if i in tr else range(8),C[i]-(i in tr)))
           for i in range(1,8)]
        for X in product(*A):
            Z=[0]*8+[-8]*56
            for j,L in enumerate(X,1):
                if j in tr:Z[8*j]=12
                for k in L:Z[8*j+k]=12
            yield Z

from collections import Counter,defaultdict
with TemporaryDirectory() as tmp:
    E={}
    for k,name in {
        'shape':'144-t8-shapes','gram':'144-t14-gram','compress':'affine-compress-safe',
        'rows':'144-t8-flat-v-profiles','smallU':'144-t10-small-U',
    }.items():
        E[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{name}.cpp'),'-o',E[k]],check=True)
    def call(k,*args,inp=''):
        return run([E[k],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   stderr=PIPE,check=True).stdout
    hist=[l for l in call('smallU',10,2).splitlines() if not l.startswith('k ')]
    assert hist==['0,8,0,8 1']
    got={}
    for r in range(3,7):
        b={0,*[1<<i for i in range(r)]}
        A=call('shape',1<<r,inp=''.join(
            f'{sum(1<<x for x in b.union(S))} 0\n'
            for S in combinations(sorted(set(range(1<<r))-b),8-len(b))))
        B=defaultdict(list)
        for line in call('gram',16,8,r,inp=A).splitlines():
            m,*Y=map(int,line.split());assert len(Y)==64
            B[m].append(Y)
        got[r]={m:len(A) for m,A in B.items()}
        for m,A in B.items():
            for Y in A:
                if r==3:
                    O={x for x,y in enumerate(Y) if y==8}
                    assert Counter(Y)=={-8:56,8:8}
                    assert all(a^b^c in O for a,b,c in product(O,repeat=3))
                else:
                    assert (r,m)==(4,32)
                    vmax={-12:2,-8:6,-4:10,4:6,8:2}
                    assert sum(vmax[y]**2 for y in Y)<=48*64
    assert got=={3:{16:1,20:1,24:1,28:1,32:1},4:{32:7},5:{},6:{}}
    profile=set()
    for e,n0,n1 in zip(range(4,9),(8,56,623,6336,30555),(2,1,10,12,69)):
        A=list(tagged(e));assert len(A)==n0
        B=call('compress',inp=''.join(' '.join(map(str,Y))+'\n' for Y in A))
        assert len(B.splitlines())==n1
        s=call('rows',24,inp=B)
        profile|={tuple(map(int,L.split()[:4])) for L in s.splitlines()}
    assert profile=={(7,1,2,32),(8,0,4,34),(8,2,2,32),(8,3,3,34)}
    assert not any(F==T==0 for e,F,T,w in profile)
    print('Eight flips: both rank-three and rank-four cases excluded.')
