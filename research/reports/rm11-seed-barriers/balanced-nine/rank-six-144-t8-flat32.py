"""Solver-free, signed-Walsh/parity replay for the 32-low affine flat."""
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

def norm(p):
    return sum((((p>>x ^ p)&1) ^ (sum((p>>(1<<b)^p)&1
                for b in range(6) if x>>b&1)%2))<<x for x in range(64))

def data(rows):
    return ''.join(' '.join(map(str,r))+'\n' for r in rows)

def q(x):
    return ((x&3)==3)^((x&12)==12)^((x&48)==48)^bool(x&1)^bool(x&2)
def b(x,y): return q(x)^q(y)^q(x^y)
def ch(x): return 1-2*x
def fw(L,a): return sum(x*ch((j&a).bit_count()%2) for j,x in enumerate(L))

S=(0,1,4,5,16,17,20,21)
assert all(not b(x,y) for x in S for y in S)
Y=[-8+ch(q(x))*sum(-ch(q(z)^b(x,z)) for z in S) for x in range(64)]
assert Counter(Y)=={-8:56,0:8}

U=defaultdict(set)
for active in (0,1):
    for L in product((-12,-4,4,12) if active else (-8,0,8),repeat=4):
        H=[fw(L,j) for j in range(4)]
        assert not any(x%8 for x in H)
        U[active,abs(H[0])//4].add((
            L.count(0)+2*(L.count(4)+L.count(-4)),L.count(0),
            tuple(sorted(abs(x)//4 for x in H[1:]))))

passed=Counter()
for s in product((1,-1),repeat=7):
    J=[abs(sum(z*ch(b(x,a)) for x,z in zip(S,(1,*s)))) for a in range(64)]
    for v in range(64):
        types=Counter((int(q(x^v)),j) for x,j in enumerate(J))
        c=sum(min((c for c,h,p in U[typ]),default=100)*n for typ,n in types.items())
        if c<=20:
            F=[x for x,j in enumerate(J) if j==8]
            assert len(F)==8 and all((a^b^c) in F for a,b,c in product(F,repeat=3))
            passed[tuple(sorted(types.items())),c]+=1
assert passed=={
    ((((0,0),24),((0,8),4),((1,0),32),((1,8),4)),8):448,
    ((((0,0),28),((1,0),28),((1,8),8)),16):64,
}

with TemporaryDirectory() as tmp:
    exe={}
    for k,name in {'compress':'affine-compress-safe','rows':'144-t8-flat-v-profiles',
                   'join':'144-t8-flat-join'}.items():
        exe[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{name}.cpp'),'-o',exe[k]],check=True)
    def call(k,inp,*args):
        return run([exe[k],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   stderr=PIPE,check=True)
    profiles=set()
    bank=defaultdict(set)
    for e,raw,expected in zip(range(4,10),(8,56,623,6336,30555,109200),(2,1,10,12,69,68)):
        A=list(tagged(e)); assert len(A)==raw
        B=[tuple(map(int,L.split())) for L in call('compress',data(A)).stdout.splitlines()]
        assert len(B)==expected and all(len(Y)==64 for Y in B)
        C=call('rows',data(B),24)
        profiles|={tuple(map(int,L.split()[:4])) for L in C.stdout.splitlines()}
        for L in C.stderr.splitlines():
            if not L.startswith('row '):continue
            i,k,f,t,*r=map(int,L.split()[1:])
            assert k==e and len(r)==10
            if (e,f,t) not in ((7,1,2),(8,2,2),(9,0,3)):continue
            M=tuple(sum(1<<j for j in range(8) if B[i][8*x+j]==12) for x in range(8))
            bank[e,M].add((*r[:8],norm(r[8])))
    assert profiles=={(7,1,2,32),(8,0,4,34),(8,2,2,32),(8,3,3,34),(9,0,3,32),
                      (9,3,2,32),(9,4,3,34)}
    # e<7 is impossible; e>=10 would force e7,e7,e10 with zero inside
    # surplus, contradicting the two required inside sixes.
    matches=set()
    for costs in combinations_with_replacement(range(4),8):
        f=2*costs.count(1)+costs.count(2);t=costs.count(0);E=24-sum(costs)
        for rows in combinations_with_replacement(sorted(profiles),3):
            if tuple(map(sum,zip(*rows)))==(E,f,t,96):matches.add(rows)
    p=(7,1,2,32)
    assert matches=={(p,p,q) for q in (p,(8,2,2,32),(9,0,3,32))}
    assert Counter(e for e,M in bank)=={7:1,8:2,9:1}
    rows=[]
    for (e,M),V in sorted(bank.items()):
        rows.append((e,*M,len(V)));rows.extend(sorted(V))
    ret=call('join',data(rows))
    print(ret.stdout,end='')
    assert ret.stderr==''
    L=[k.split() for k in ret.stdout.splitlines()]
    assert [int(k[10]) for k in L]==[0,221184,36864,0] or [int(k[10]) for k in L]==[0,36864,221184,0]
    assert all(k[11:]==['polar','0','distinct','0'] for k in L)
