#!/usr/bin/env python3
"""Independent literal F2^2 checker using all palette maps, not bit-packed profile recurrence."""
import itertools
from profiles import closure

def reflect(row, palette):
    return tuple(palette[x] for x in row)

palettes=[(0,)+p for p in itertools.permutations((1,2,3))]
seeds={(frozenset([tuple(3*(j==i) for j in range(3))]),1<<i) for i in range(3)}

def product(a,b):
    out=set()
    for x in a:
        for y in b:
            for pa in palettes:
                if pa[3]==3: continue
                xx=reflect(x,pa)
                for pb in palettes:
                    if pa[3]^pb[3]!=3: continue
                    yy=reflect(y,pb)
                    out.add(tuple(i^j for i,j in zip(xx,yy)))
    return frozenset(out)

# A real stem-3 coloring gives three literal terminal values with total 3.
def encode(x):
    p=sum((((x[i]>>1)^x[i])&1)<<i for i in (0,1))
    v=sum((x[i]>>1)<<i for i in (0,1))
    return 4*p+v

def replay():
    found=seeds
    while True:
        new=found|{(product(a,b),s|t) for (a,s),(b,t) in itertools.combinations_with_replacement(found,2)}
        if found==new:break
        found=new
    assert {(frozenset(map(encode,f)),s) for f,s in found}==set(closure())
    pairs=0; excluded=[]
    for f,s in found:
        if s&3!=3:continue
        for a,b in itertools.product(range(2),repeat=2):
            # Only large arm 1 varies at x, and only large arm 2 at y.
            assert any((x^(a*1) in (0,u)) and (y^(b*2) in (0,v))
                       for x,y,z in f for u,v in ((2,1),(2,3),(3,1)))
            pairs+=1
        possible={n for x,y,z in f for r in (2,3)
                  for n in range(4) if (x^(n&1) in (0,r)) and (y^(n>>1) in (0,r))}
        if len(possible)<4:
            assert possible=={1,2,3}
            excluded.append((s,sorted(map(encode,f))))
    assert sorted(excluded)==[(3,[13,14]),(7,[6,7,9,11]),(7,[6,7,9,11,13,14])]
    print('PASS literal palette closure',len(found),'both marks',pairs//4,'heavy anchor pairs',pairs,
          'full-H missing-two exceptions',sorted(excluded))

if __name__=='__main__':
    replay()
