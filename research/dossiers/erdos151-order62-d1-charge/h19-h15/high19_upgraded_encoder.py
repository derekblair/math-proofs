from itertools import combinations, product
import high19_encoding as sat
from data import J
from high19_support import model19
from high19_credit import upgraded
def anchor(F,V,bits,h,s):
    P={v[1:]:bits[j][0] for j,v in enumerate(V) if v[0]=='D'}
    def pair(u,v):return P[tuple(sorted((u,v)))]
    # If s=0 use empty, s=1 fix 9--10, if s=2 fix star centered at 9.
    for i,j in combinations(range(9,12),2):F.add(pair(i,j) if (i,j) in ((9,10),(9,11))[:s] else -pair(i,j))
    # D19 H15 s=0 unlike D20 H15 is not ruled out.
    if h==15:
      for u in range(9):F.add(*(pair(u,g) for g in range(9,12)))
      for a,b in combinations(range(9,12),2):
        if (a,b) in ((9,10),(9,11))[:s]:continue
        L=[]
        for u in range(9):
          p=F.var();l=pair(a,u);q=pair(b,u)
          F.add(-p,l);F.add(-p,q);F.add(-l,-q,p);L.append(p)
        F.add(F.ge(tuple(L),2))

def enc(r,D,h,s,with_hall=True,with_gate=True):
    S=J[r]['S'][:9];Z=9 # model z=9 generates only triples; undo old ghost decrement
    raw=sat.model
    def remodel(r,ds,z):
        return model19(r,ds,s)
    sat.model=remodel
    try:F,V,bits,rows,lo,hi,_=(sat.hall if with_hall else sat.encoding)(r,D,Z,(9,10),skip_cost=True,anchor_gate=False)
    finally:sat.model=raw
    anchor(F,V,bits,h,s)
    Ds=tuple(sorted(set(D)))
    A=[F.var() for u in Ds] if with_gate else []
    # A selected positive C9 old necessarily retains root and all old
    # neighbors by frame core-equality. It uses 8-d of its large columns.
    # Counting ALL large-column mask incidences is a safe upper bound
    # even for deficit-two olds that can omit one large column.
    if with_gate:
        for u,p in zip(Ds,A):
            N={v for v in range(9) if S[u]>>v&1};m=8-len(N)
            L=[b for v,B in zip(V,bits) if v[0]=='X' and u in v[1] for b in B for _ in N.intersection(v[1])]
            F.add(-p,F.ge(tuple(L),14-len(N)-m*m//4))
    if with_gate:
      from high19_profiles import signatures
      from collections import Counter
      for u,p in zip(Ds,A):
        N=tuple(v for v in range(9) if S[u]>>v&1)
        L={}
        for v,B in zip(V,bits):
          if v[0]!='X' or u not in v[1]:continue
          m=sum(1<<j for j,n in enumerate(N) if n in v[1])
          L.setdefault(m,[]).extend(B)
        options=[]
        for q in signatures(len(N)):
          cnt=Counter(q)
          if any(len(L.get(m,()))<n for m,n in cnt.items()):continue
          flag=F.var();options.append(flag)
          for m,n in sorted(cnt.items()):F.add(-flag,F.ge(tuple(L[m]),n))
        F.add(-p,*options)
    for ptn in product((False,True),repeat=len(A)):
        active=[u for u,on in zip(Ds,ptn) if on] if A else Ds
        L=[B[0] for v,B in zip(V,bits) if v[0]=='M' for _ in range(upgraded(S,active,*v[1:]))]
        F.add(*(-p if i else p for p,i in zip(A,ptn)),-F.ge(tuple(L),4))
    return F,V,bits,rows,lo,hi
