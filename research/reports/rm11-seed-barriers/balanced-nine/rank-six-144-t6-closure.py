from collections import defaultdict
import os
from pathlib import Path
from subprocess import run, Popen, PIPE
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent

def omega(Y):
    return sum((y+8)%3!=0 for y in Y)

def align(Y,k,uniform=False):
    O={x for x,y in enumerate(Y) if (y+8)%3}
    seeds=([0,a] for a in range(1,64)) if k==1 else (
        [0,a,b,a^b] for a in range(1,64) for b in range(a+1,64) if b<(a^b))
    B=[]
    for H in seeds:
        base=len(H)
        for x in range(1,64):
            if x not in H:
                H.extend(x^t for t in H[:])
        assert len(set(H))==64
        c=[sum(t in O for t in H[i:i+base]) for i in range(0,64,base)]
        if uniform and any(x not in (0,base) for x in c):
            continue
        B.append((sum(x>0 for x in c),tuple(Y[i] for i in H)))
    return min(B)[1]

def data(bank):
    return ''.join(' '.join(map(str,y))+'\n' for y in bank)

from itertools import combinations
from runpy import run_path
V=run_path(str(P/'rank-six-144-t6-scalar.py'))['replay_banks']
assert all(any(all(Y[x]==-8 for x in range(64)
                   if (a&x).bit_count()%2==p)
               for a in range(1,64) for p in (0,1))
           for Y in V[2,2,18])
with TemporaryDirectory() as d:
    E={}
    for nam in ('144-v-tag-orbits','affine-compress-safe','t12-r4-prefix'):
        E[nam]=str(Path(d)/nam)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{nam}.cpp'),'-o',E[nam]],check=True)
    def call(nam,*args,inp):
        return run([E[nam],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout.splitlines()
    def collapse(A):
        return [tuple(map(int,l.split())) for l in call('affine-compress-safe',inp=data(A))]
    for r in (3,4):
        A=[align(Y,2) for Y in collapse(sorted(V[0,r,26]))]
        n=1 if r==3 else 2
        assert len(A)==n and all(omega(Y)==24 for Y in A)
        assert call('t12-r4-prefix',2,98,1,inp=data(A))==[
            *[f'root {j} joined 0' for j in range(1,n+1)],f'joined 0/{n}']
    T0=collapse(sorted(V[0,4,30]))
    assert len(T0)==2
    for Y,r in zip(T0,(37,31)):
        Y=align(Y,2)
        T=[]
        X=[j for j,y in enumerate(Y) if y==-8]
        assert len(X)==40 and omega(Y)==24
        for d in range(4):
            for S in combinations(X,d):
                Z=list(Y)
                for j in S:Z[j]=12
                T.append(Z)
        M=collapse(T)
        assert len(M)==r
        for z in M:
            tag=sum(1<<j for j,y in enumerate(z) if y==12)
            A=[-8 if y==12 else y for y in z]
            assert call('144-v-tag-orbits',6,-1,3,inp=data([A])+str(tag)+'\n')==[
                'root 1 row 0','joined 0/1']
    A=collapse(sorted(V[1,3,34]))
    assert len(A)==1
    Y=align(A[0],2)
    assert omega(Y)==32 and Y.count(-8)==32
    T=[]
    for j,y in enumerate(Y):
        if y==-8:
            Z=list(Y);Z[j]=12;T.append(Z)
    M=collapse(T)
    assert len(M)==3
    for z in M:
        assert z.count(12)==1
        tag=1<<z.index(12)
        A=[-8 if y==12 else y for y in z]
        assert call('144-v-tag-orbits',2,92,1,inp=data([A])+'0\n'+str(tag)+'\n')==[
            'root 1 joined 0','joined 0/1']
print('Rank-six weight-144 deviation six excluded')
