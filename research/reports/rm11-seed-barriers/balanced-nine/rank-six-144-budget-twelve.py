from itertools import combinations,product
from collections import defaultdict,Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,PIPE
import os
P=Path(__file__).resolve().parent
Q=sum(1<<x for x in range(64) if not (((x&3)==3)^((x&12)==12)^((x&48)==48)))
U=(1<<64)-1;S=U^Q
def mons(d):
    return [sum(1<<x for x in range(64) if x&m==m)
       for k in range(d+1) for A in combinations(range(6),k)
       for m in [sum(1<<i for i in A)]]
def puncture(mask,d):
    B={};K=[]
    for a in mons(d):
        while v:=a&mask:
            j=v.bit_length()-1
            if j not in B:B[j]=a;break
            a^=B[j]
        if not a&mask:K.append(a)
    def syndrome(x):
        for j in sorted(B,reverse=True):
            if x>>j&1:x^=B[j]&mask
        return x
    return len(B),K,syndrome
rk,K,synd=puncture(Q,3)
assert rk==35 and all(synd(1<<x) for x in range(64) if Q>>x&1)
Z=[0]
for k in K:Z += [a^k for a in Z]
assert Counter(v.bit_count() for v in Z)=={0:1,12:63,16:63,28:1}
# Check every applicable parity half, no assumed orbit shortcut.
halves=0
for a,b in product(range(1,64),range(2)):
    H=sum(1<<x for x in range(64) if (a&x).bit_count()%2==b)
    assert (Q&H).bit_count() in (16,20)
    if (Q&H).bit_count()!=16:continue
    halves+=1
    assert puncture(H,2)[0]==16
    assert puncture(H&Q,2)[0]==puncture(H&S,2)[0]==15
assert halves==63
T=defaultdict(set)
for q in (0,1):
 for vals in product((-3,-1,1,3) if q else (-2,0,2),repeat=4):
    W=tuple(sum(v*(1-2*((i&j).bit_count()%2)) for i,v in enumerate(vals)) for j in range(4))
    h=vals.count(0);c=h+2*sum(abs(x)==1 for x in vals)
    if any(v%4 for v in W):
        if not q and h==1:assert sorted(map(abs,W))==[2,2,2,6]
        if q and c==0:assert sorted(map(abs,W))==[6]*4
        continue
    b=sum((v//4%2)<<i for i,v in enumerate(W))
    T[q,b].add((c,abs(W[0])//4,h))
assert all(b.bit_count()==3 for (q,b),R in T.items() if q and any(c==2 for c,_,_ in R))

with TemporaryDirectory() as tmp:
 E={}
 for name in ('parity','inverse'):
    E[name]=str(Path(tmp)/name)
    run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
        str(P/f'rank-six-144-budget-twelve-{name}.cpp'),'-o',E[name]],check=True)
 z=run([E['parity']],stdout=PIPE,text=True,check=True).stdout
 W=[]
 for l in z.splitlines():
    f=l.split()
    if f[0]=='orbit':W.append(tuple(map(int,f[4:])))
 assert len(W)==9
 large=set()
 for i,p in enumerate(W,1):
    modes=[T[Q>>x&1,sum((s>>x&1)<<j for j,s in enumerate(p))] for x in range(64)]
    d={(0,0):1}
    for menu in modes:
        e=defaultdict(int)
        for (c,h),v in d.items():
            for c0,j,h0 in menu:
                if c+c0<=12:e[c+c0,min(2,h+h0)]|=v<<(j*j)
        d=e
    possible={n for n in range(18,29,2) if d.get((12,2),0)>>(4*n)&1}
    if i in (7,8,9):
        assert not possible
        continue
    if i in (1,2,3):
        assert p[0]==0
        exceptions=(p[1]|p[2]|p[3])&S
        assert exceptions.bit_count() in (4,6)
        # J is 0 or 8. Two magnitude-8 active positions would
        # need a pair of cost-2 parity-three active menus.
        assert not any((b:=sum((s>>x&1)<<j for j,s in enumerate(p))).bit_count()==3
                       for x in range(64) if Q>>x&1)
        assert 12-2*exceptions.bit_count()<=4
        # At most one active nonzero: no cubic codeword of
        # this puncture has weight one. On S the full weight-28
        # word hits a compulsory zero exception.
        assert {u.bit_count() for u in Z if not u&exceptions}<={0,12,16}
        continue
    # Enumerate the exact possible root magnitudes, relaxing only
    # local signs (which are tested exhaustively by inversion).
    n=64;mc=[0]*(n+1);mn=[0]*(n+1);mx=[0]*(n+1)
    for x in range(n-1,-1,-1):
        mc[x]=mc[x+1]+min(m[0] for m in modes[x])
        mn[x]=mn[x+1]+min(m[1]**2 for m in modes[x])
        mx[x]=mx[x+1]+max(m[1]**2 for m in modes[x])
    def search(x,c,e,h,a,b,d):
        if c+mc[x]>12 or not any(e+mn[x]<=4*k<=e+mx[x] for k in possible):return
        if x==64:
            if c==12 and h>=2:large.add((a,b,d))
            return
        for k,j,h0 in modes[x]:
            ss=1<<x
            search(x+1,c+k,e+j*j,h+h0,a|(ss if j==1 else 0),
                   b|(ss if j==2 else 0),d|(ss if j==3 else 0))
    search(0,0,0,0,0,0,0)
 actual=run([E['inverse']],input=''.join(f'{a} {b} {c}\n' for a,b,c in sorted(large)),
            stdout=PIPE,stderr=PIPE,text=True,check=True)
 assert not actual.stdout,actual.stdout
 print('actual root spectra inverted:',len(large),actual.stderr.strip())
 print('budget twelve forces deletion weight at most sixteen')
