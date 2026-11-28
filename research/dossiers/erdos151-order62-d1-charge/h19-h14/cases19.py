from pathlib import Path
import sys
P=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(P/'h15'))
import support
from support import J
import encoding19
from itertools import combinations, permutations, product

def group(S):
    E={p for p in combinations(range(9),2) if S[p[0]]>>p[1]&1}
    groups=[tuple(u for u,m in enumerate(S) if m.bit_count()==d) for d in sorted({m.bit_count() for m in S})]
    L=[]
    for g in product(*(permutations(t) for t in groups)):
        P=dict((u,v) for t,p in zip(groups,g) for u,v in zip(t,p))
        if {tuple(sorted((P[u],P[v]))) for u,v in E}==E:L.append(P)
    return L

def point(S,D,u,k,m):
    d=S[u].bit_count();a=sum(bool(S[u]>>v&1) for v in set(D))
    if (k,d) in support.BASE or a==0 and (k,d) in support.FULL:return 4
    if a==0 and (k,d)==(5,3) and sum(x.bit_count() for x in m)==5:return 2
    if a<=1:return support.W.get((k,d),0)
    return 0

def anchor(F,V,bits,h,s):
    P={v[1:]:bits[j][0] for j,v in enumerate(V) if v[0]=='D'}
    def pair(u,v):return P[tuple(sorted((u,v)))]
    # If s=0 use empty, s=1 fix 9--10, if s=2 fix star centered at 9.
    for i,j in combinations(range(9,12),2):F.add(pair(i,j) if (i,j) in ((9,10),(9,11))[:s] else -pair(i,j))

def encoding(r,D,s):
    S=J[r]['S'][:9]
    F,V,bits,rows,lo,hi=encoding19.hall(r,D,s)
    anchor(F,V,bits,14,s)
    Ds=tuple(sorted(set(D)))
    A=[F.var() for u in Ds] 
    # A selected positive C9 old necessarily retains root and all old
    # neighbors by frame core-equality. It uses 8-d of its large columns.
    # Counting ALL large-column mask incidences is a safe upper bound
    # even for deficit-two olds that can omit one large column.
    if A:
        for u,p in zip(Ds,A):
            N={v for v in range(9) if S[u]>>v&1};m=8-len(N)
            L=[b for v,B in zip(V,bits) if v[0]=='X' and u in v[1] for b in B for _ in N.intersection(v[1])]
            F.add(-p,F.ge(tuple(L),14-len(N)-m*m//4))
    for ptn in product((False,True),repeat=len(A)):
        active=[u for u,on in zip(Ds,ptn) if on] if A else Ds
        L=[B[0] for v,B in zip(V,bits) if v[0]=='M' for _ in range(point(S,active,*v[1:]))]
        F.add(*(-p if i else p for p,i in zip(A,ptn)),-F.ge(tuple(L),4))
    return F
