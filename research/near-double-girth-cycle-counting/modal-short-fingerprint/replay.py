from itertools import combinations
from collections import Counter
from core import canon,completions,check,setup,vec

def profile(n,G,a):
    P,B,_=setup(n,G,G); A=[[0]*(a+1) for _ in range(n)]
    for e,(u,v) in enumerate(P):
        for h,S in enumerate(vec(B,e,a)):
            if h:A[u][h]+=S[e]
    return tuple(map(tuple,A))

def test(b,c,k,stats):
    n=b*c
    def v(x,y):return (x%b)*c+(y%c)
    X=canon((v(x,y),v(x+dx,y+dy)) for x in range(b) for y in range(c)
            for dx,dy in ((1,0),(0,1)))
    assert min(k,b-k)>=4
    rm={(v(0,0),v(0,1)),(v(k,0),v(k,1))}
    add={(v(0,0),v(k,0)),(v(0,1),v(k,1))}
    G=(X-rm)|add
    assert all(sum(u in e for e in G)==4 for u in range(n))
    GX=profile(n,X,4);GG=profile(n,G,4)
    assert len(set(GX))==1
    modal,freq=Counter(GG).most_common(1)[0]
    assert modal==GX[0] and freq>n//2
    W={u for u in range(n) if GG[u]!=modal}
    assert set().union(*(set(e) for e in rm|add))<=W
    # Directly exclude new short cycles, independently of the modal calculation.
    for e in add:
        u,vv=e;front={u}
        for l in range(3):
            front={z for f in G-{e} for x,z in (f,f[::-1]) if x in front}
            assert vv not in front
    EE=sorted(e for e in G if set(e)<=W)
    choices={frozenset(Y) for E in combinations(EE,2)
             for Y in completions(n,G-set(E),2,'delete')}
    assert frozenset(X) in choices
    stats['fixtures']+=1;stats['abnormal vertices']+=len(W)
    stats['enumerated candidate bases']+=len(choices)
    # Run the exact low-rank profile and independent all-root oracle on the
    # genuine completion plus a fixed, deterministic selection of fakes.
    sel=[frozenset(X)]+sorted(choices-{frozenset(X)},key=lambda x:sorted(x))[::max(1,len(choices)//8)]
    truth=profile(n,G,5);pred=[]
    for Y in sel:
        A,R=check(n,G,Y,None,5);A=tuple(map(tuple,A))
        assert tuple(map(tuple,R))==truth
        if Y==X:assert A==truth
        pred.append(A)
        stats['sampled propagated predictions']+=1
        stats['false candidate predictions']+=(A!=truth)
    pred.sort()
    for u in range(n):
        if pred[0][u]!=pred[-1][u]:
            stats['disagreements']+=1;pred=[P for P in pred if P[u]==truth[u]]
    assert pred and all(P==truth for P in pred)

S=Counter()
for b,c,k in ((10,5,5),(11,5,5),(12,5,6),(12,6,5)):
    test(b,c,k,S)
assert S['false candidate predictions'] and S['disagreements']
print('PASS',dict(sorted(S.items())))
