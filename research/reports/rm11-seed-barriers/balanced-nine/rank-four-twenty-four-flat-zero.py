from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import runpy
R=runpy.run_path(str(Path(__file__).resolve().parent/'rank-four-twenty-four-defect-screen.py'))
A,Z,local=R['A'],R['Z'],R['local']
Q=defaultdict(list);S=[]
for w,J in local():
    if w==10:Q[tuple(a for a in A if J[a])].append(J)
    if w==6:S.append(J)
assert all(len({tuple(map(abs,j)) for j in opts})==1 for opts in Q.values())
assert len({tuple(map(abs,j)) for j in S})==1
# Repeat the all-flat cover and energy screen for the 0 weight-12 branch.
q=sorted(Q)
covers=[]
def gen(at,rows,cap):
    if len(rows)==10:
        assert not any(cap.values());covers.append(tuple(rows));return
    for i in range(at,len(q)):
        row=q[i]
        if any(not cap[a] for a in row):continue
        for a in row:cap[a]-=1
        gen(i,rows+[row],cap)
        for a in row:cap[a]+=1
gen(0,[],dict.fromkeys(A,4))
def energy(rows):
    E=[sum(Q[r][0][a]**2 for r in rows)+2*S[0][a]**2 for a in Z]
    return E[0]<=48 and all(e<=64 and e%8==0 for e in E)
covers=[c for c in covers if energy(c)]
assert len(covers)==6

def span(B):
    T=[0]
    for a in B:T+=[x^a for x in T]
    return T

def placements(rows):
    code={0}
    for a in range(16):
        m=sum((Q[r][0][a]%4==2)<<i for i,r in enumerate(rows))
        code.update({x^m for x in code})
    Qrep=lambda i:min(i^x for x in code)
    B=[];bs={Qrep(0):0}
    for i in range(10):
        z=Qrep(1<<i)
        if z in bs:continue
        k=1<<len(B)
        B.append(z)
        bs.update({Qrep(z^x):k|b for x,b in list(bs.items())})
    V=[bs[Qrep(1<<i)] for i in range(10)]
    d=len(B)
    assert d in (5,6)
    K=[(k,) for k in range(1,1<<d)] if d==5 else [
        (k,l) for k,l in combinations(range(1,1<<d),2) if l<k^l]
    for ker in K:
        cs={}
        p=list(ker);T=set(span(p))
        for a in range(1,1<<d):
            if a in T:continue
            p.append(a)
            T|={a^x for x in T}
        for i,a in enumerate(span(p)):cs[a]=i>>(d-4)
        W=tuple(cs[v] for v in V)
        if 0 not in W and len(set(W))==10:yield W

from functools import lru_cache
@lru_cache(maxsize=100000)
def column_allowed(A,balance):
    amp=[t for x,t in A];pos=[x for x,t in A]
    W=[[a*(-1 if (b&x).bit_count()&1 else 1) for a,x in zip(amp,pos)] for b in range(16)]
    S=[sum(w) for w in W]
    X=[]
    for k in range(1<<len(A)):
        if (not balance or S[0]==0) and all(x in (0,-8,8) for x in S):
            X.append(k^(k>>1))
        if k+1==1<<len(A):break
        j=((k+1)&-(k+1)).bit_length()-1
        g=k^(k>>1)
        fac=2 if g>>j&1 else -2
        S=[x+fac*w[j] for x,w in zip(S,W)]
    return X

cts=Counter()
for rows in covers:
    amp=[tuple(abs(x) for x in Q[r][0]) for r in rows]+[tuple(abs(x) for x in S[0])]*2
    for T in placements(rows):
        cts['placement']+=1
        for U in combinations([x for x in range(1,16) if x not in T],2):
            P=T+U
            cts['spare']+=1
            ok=True
            for a in sorted(Z,key=lambda j:(sum(bool(row[j]) for row in amp), j!=0)):
                idx=[i for i in range(12) if amp[i][a]]
                signs=column_allowed(tuple(sorted((P[i],amp[i][a]) for i in idx)),a==0)
                if not signs:ok=False;break
            if ok:
                cts['one-col']+=1
                print('possible',rows,P,flush=True)
assert cts==Counter({'spare':900,'placement':90})
print(cts)
