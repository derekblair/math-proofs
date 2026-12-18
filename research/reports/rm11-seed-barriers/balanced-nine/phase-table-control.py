"""Independent quadratic reconstruction and radical differential."""
from itertools import combinations
from random import Random
R=Random(464654)
edges=list(combinations(range(7),2))
def parity(x):return x.bit_count()&1
def radical(rows):
    basis={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i not in basis:
                basis[i]=row
                break
            row^=basis[i]
    if len(basis)!=6:return 0
    z=0
    for i in range(7):
        if i not in basis or parity(basis[i]&z):z|=1<<i
    return z
for _ in range(16000):
    q=R.randrange(1<<29)
    off=sum(parity(q&((1<<0)|(1<<(i+1))|(1<<(j+1))))<<p for p,(i,j) in enumerate(edges))
    key=(q>>8)^off
    rows=[sum(((key>>p)&1)<<(b if a==i else a) for p,(a,b) in enumerate(edges) if i in (a,b)) for i in range(7)]
    z=radical(rows)
    direct=[u for u in range(1,128) if all(not parity(u&row) for row in rows)]
    assert z==(direct[0] if len(direct)==1 else 0)
    if not z:continue
    l=((q>>1)&127)^(127 if q&1 else 0)
    col=sum(((key>>p)&1) for p,(i,j) in enumerate(edges) if ((z>>i)&(z>>j)&1))&1
    h=col^parity(l&z)
    # Interpolate from the 29 samples independently of matrix reduction.
    terms=[q>>p&1 for p in range(8,29)]
    known=sum((val^((q>>(i+1))&1)^((q>>(j+1))&1)^(q&1)) for val,(i,j) in zip(terms,edges) if ((z>>i)&(z>>j)&1))
    known+=sum(((q>>(i+1))&1)^(q&1) for i in range(7) if z>>i&1)
    assert h==(known&1)
print("terminal 16000 independent radical and parity comparisons")
