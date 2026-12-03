from collections import Counter
from itertools import combinations_with_replacement,product
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    exe=str(Path(td)/'root')
    run(['c++','-O3','-std=c++20',str(P/'rank-six-t10-root.cpp'),'-o',exe],check=True)
    lines=check_output([exe,'2','3'],text=True).splitlines()
assert len(lines)==4
for l in lines:
    W=list(map(int,l.split()))
    omega={t for t in range(8) if (W[8*t]+8)%3}
    assert len(omega)==1
    o=next(iter(omega))
    hs=[]
    for a in range(1,8):
        H={x^o for x in range(1,8) if (a&x).bit_count()%2}
        hs.append(tuple(sorted(Counter(W[8*x+j] for x in H for j in range(8)).items())))
    assert Counter(hs)=={((-8,32),):1,((-14,4),(-8,16),(-2,12)):6}

# Choose quotient coordinates with the all--8 plane at x_3=1.
H=[{x for x in range(1,8) if (a&x).bit_count()%2} for a in range(1,8)]
K=list(product(range(1,8),(3,5,6,7)))
seen=Counter()
for n in range(3,6):
 for P in combinations_with_replacement(K,n):
    z=sum(m.bit_count() for _,m in P)
    if z not in (9,10):continue
    seen[z]+=1
    RS=[tuple(sum(bool(m>>b&1) for x,m in P if x in A) for b in range(3)) for A in H]
    if min(RS[3])<2 or any(x%2 for x in RS[3]):continue
    if any(min(r)<1 or r.count(1)>1 for r in RS):continue
    raise AssertionError((z,P,RS))
print(dict(seen),'all excluded')
