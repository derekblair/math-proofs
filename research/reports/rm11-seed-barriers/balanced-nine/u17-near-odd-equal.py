from runpy import run_path
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
a=run_path('high-support-bounds.py')
small,rank,H,mask=[a[k] for k in ('small','rank','H','mask')]
def one(S):return H([int(i in S) for i in range(32)])
def chi(x,y):return (x&y).bit_count()&1
stats=Counter()
for d,A,extra,sgn,E in small(6):
    if d!=4 or E.bit_count()!=24:continue
    S=A+list(extra); U=one(S)
    holes={j for j in range(32) if not E>>j&1}
    periods=[r for r in range(1,32) if {x^r for x in holes}==holes]
    assert periods==[16]
    K=sorted(j for j in holes if j<16)
    assert len(K)==4 and rank([x^K[0] for x in K[1:]])==3
    stats['rank4 support24']+=1
    for r in range(1,32):
        if len(holes&{j^r for j in holes})!=4:continue
        taken=set();full=[];half=[]
        for j in range(32):
            if j in taken:continue
            taken|={j,j^r}
            n=int(j in holes)+int((j^r) in holes)
            if n==2:full.append(j)
            if n==1:half.append(j)
        assert (len(full),len(half))==(2,4)
        for hs in combinations(half,3):
            J=full+list(hs)
            stats["five quotient cells"]+=1
            if rank([r]+[j^J[0] for j in J[1:]])!=5:continue
            shift=reduce(xor,J)
            J=[j^shift for j in J]
            odd=[]
            for z in J:
                X=[v for v in range(32) if not chi(v,r) and all(chi(v,y)==int(z!=y) for y in J)]
                assert len(X)==1
                odd+=X
            assert len(set(odd))==5 and reduce(xor,odd)==0
            W=one(odd)
            stats['basis pairs']+=1
            for x in range(32):
                V=[u*(1-2*chi(x,y)) for y,u in enumerate(U)]
                stats['translation tests']+=1
                if max(max(abs(3*W[y]+V[y]),abs(W[y]-V[y])) for y in range(1,32))<=11:
                    stats['unsigned live']+=1
                    print('unsigned-live',d,A,extra,sgn,r,J,S,odd,x)
print(dict(stats))

assert stats==Counter({"rank4 support24":10,"five quotient cells":480})
