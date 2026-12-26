"""Independent check of the final multiset join from the exact signed row export."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

menu=defaultdict(set)
for Y in product((-14,-6,2,10),repeat=4):
    mu=sum(Y)//4
    w=tuple(sorted(abs(sum(y*(-1)**((i&j).bit_count())
                          for i,y in enumerate(Y)))//4 for j in (1,2,3)))
    m=sum(x in (-6,2) for x in Y)-int((mu+8)%3!=0)
    menu[mu,w].add(m)

def check(Y,R):
    size=len(R)
    B=[defaultdict(int) for _ in range(64)]
    W=defaultdict(int)
    weights=[]
    for i,P in enumerate(R):
        assert len(P)==64 and all(x in range(0,13,2) for x in P)
        sq=sum(x*x for x in P)
        assert sq%128==0
        weights.append(sq//64)
        W[sq//64]|=1<<i
        assert sum(x%3!=0 for x,y in zip(P,Y) if (y+8)%3==0)<=3
        for x,v in enumerate(P):
            B[x][v]|=1<<i
    data=[]
    for x,mu in enumerate(Y):
        masks={}
        for a,b in product(B[x],repeat=2):
            it=0
            for c,J in B[x].items():
                if menu.get((mu,tuple(sorted((a,b,c))))):it|=J
            masks[a,b]=it
        data.append(masks)
    cols=sorted(range(64),key=lambda x:
                sum(m.bit_count() for m in data[x].values())/(len(B[x])**2))
    for j,Q in enumerate(R):
      for i in range(j+1):
        P=R[i]
        J=W.get(96-weights[i]-weights[j],0) & ~((1<<j)-1)
        if not J:continue
        for x in cols:
            J&=data[x][P[x],Q[x]]
            if not J:break
        while J:
            bit=J&-J;J^=bit;k=bit.bit_length()-1
            possible={0}
            for x,S in enumerate(zip(P,Q,R[k])):
                u=menu[Y[x],tuple(sorted(S))]
                possible={a+b for a in possible for b in u if a+b<=6}
                if not possible:break
            assert 6 not in possible,(i,j,k)
    return size

lines=iter(Path(sys.argv[1]).read_text().splitlines())
for j,expected in enumerate((1752,1200,1104,2048,1024),1):
    assert next(lines)==f'begin {j}'
    Y=tuple(map(int,next(lines).split()))
    R=[]
    for line in lines:
        if line=='end':break
        R.append(tuple(map(int,line.split())))
    assert len(set(R))==expected==check(Y,R)
    print(j,expected,'no admissible three-row join')
    assert next(lines)==f"root {j} joined 0"
assert [q for q in lines if not q.startswith('root ')]==['joined 0/5']
