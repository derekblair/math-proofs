from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path
import ast,runpy
root=Path(__file__).resolve().parent
R=runpy.run_path(str(root/'rank-four-twenty-four-defect-screen.py'))
A,Z,local=R['A'],R['Z'],R['local']
Q=defaultdict(set); D=defaultdict(set); E=defaultdict(set)
for w,J in local():
    v=tuple(abs(J[a]) for a in Z)
    if w==10:Q[tuple(a for a in A if J[a])].add(v)
    if w==12:
        a,=tuple(a for a in A if J[a]);D[a].add(v)
    if w in (6,8):E[w].add(v)
assert all(len(v)==1 for v in Q.values())

def span(B):
    T=[0]
    for a in B:T+=[x^a for x in T]
    return T

def placements(rows):
    n=len(rows)
    code={0}
    for a in range(16):
        m=sum((a in r if a in A else next(iter(Q[r]))[Z.index(a)]==2)<<i for i,r in enumerate(rows))
        code|={x^m for x in code}
    rep=lambda x:min(x^y for y in code)
    bs={rep(0):0};d=0
    for i in range(n):
        z=rep(1<<i)
        if z in bs:continue
        k=1<<d;d+=1
        bs.update({rep(z^x):k|b for x,b in list(bs.items())})
    V=[bs[rep(1<<i)] for i in range(n)]
    assert d in (4,5)
    ranks=[4] if n>=8 else [3,4]
    for r in ranks:
        k=d-r
        K=[()] if k==0 else [(j,) for j in range(1,1<<d)] if k==1 else [
            (j,l) for j,l in combinations(range(1,1<<d),2) if l<j^l]
        for ker in K:
            P=list(ker); T=set(span(P))
            for a in range(1,1<<d):
                if a not in T:
                    P.append(a);T|={a^x for x in T}
            cs={a:i>>k for i,a in enumerate(span(P))}
            W=tuple(cs[v] for v in V)
            if 0 not in W and len(set(W))==n:yield W

@lru_cache(maxsize=100000)
def column(A,balance):
    amp=[t for x,t in A];pos=[x for x,t in A]
    W=[[a*(-1 if (b&x).bit_count()&1 else 1) for a,x in zip(amp,pos)] for b in range(16)]
    S=[sum(w) for w in W]
    for k in range(1<<len(A)):
        if (not balance or S[0]==0) and all(x in (0,-8,8) for x in S):return True
        if k+1==1<<len(A):break
        j=((k+1)&-(k+1)).bit_length()-1
        g=k^(k>>1);fac=2 if g>>j&1 else -2
        S=[x+fac*w[j] for x,w in zip(S,W)]
    return False

def covers(active, n):
    qs=[q for q in sorted(Q) if set(q)<=set(active)]
    cap=dict.fromkeys(active,4)
    def rec(start,chosen):
        if len(chosen)==len(active):
            assert not any(cap.values())
            yield tuple(chosen)
            return
        for i in range(start,len(qs)):
            q=qs[i]
            if any(not cap[a] for a in q):continue
            for a in q:cap[a]-=1
            yield from rec(i,chosen+[q])
            for a in q:cap[a]+=1
    return rec(0,[])


def replay():
    cnt=Counter()
    # In 110 occupied entries, the candidate filler profiles
    # n12=1,2,5 have respectively one spare weight 8 / 6 / none.
    for n12,spare in [(1,8),(2,6),(5,None)]:
        for T in combinations(A,n12):
            for rows in covers(tuple(a for a in A if a not in T),n12):
                banks=[]
                base=[next(iter(Q[r])) for r in rows]
                choices=[list(D[a]) for a in T]+([list(E[spare])] if spare is not None else [])
                for e in product(*choices):
                    amps=base+list(e)
                    lim=[64-sum(a[j]**2 for a in amps) for j in range(6)]
                    if min(lim)<0 or sum(lim)!=64 or any(x%8 for x in lim):continue
                    if lim[0]<8 or any(lim[0]+x<16 for x in lim[1:]):continue
                    banks.append(amps)
                if not banks:continue
                assert n12==2
                cnt['covers']+=1
                for W in placements(rows):
                    cnt['distinct positions']+=1
                    rem=[a for a in range(1,16) if a not in W]
                    for amps in banks:
                        cols=[(i,tuple(j for j,J in enumerate(amps) if J[i])) for i in range(6)]
                        cols.sort(key=lambda c:(len(c[1]),c[0]!=0))
                        for V in permutations(rem,len(amps)-len(W)):
                            cnt['full placement']+=1
                            P=W+V
                            if all(column(tuple(sorted((P[j],amps[j][i]) for j in idx)),i==0) for i,idx in cols):
                                cnt['unary feasible']+=1
    assert cnt==Counter({'full placement':63000,'distinct positions':300,'covers':30}),cnt
    print(dict(cnt))


if __name__=='__main__':
    replay()
