from itertools import combinations
from pathlib import Path
from peel_spectra import D,bounds,profiles
from cap5 import cap,matrices
from cover_peel_exact import catalog
from gap_union5 import cut

for k in (3,4,5):
    A=set()
    for S in combinations(range(k+2,33),5):
        if any(s+2 in D for s in S) or not bounds(S):continue
        if not all(any(s-r in D for s in S) for r in range(-1,k+1)):continue
        sums={a+b for a,b in combinations(S,2)}
        if all(any(t+1-2*j in D for t in sums) for j in range(k+1)):A.add(S)
    C=profiles(k)
    assert A=={S for S in C if S[-1]<=32}
    pool=[tuple(x-k for x in T) for T in C]
    base=[S for S in pool if S[-1]+1<=cap(S)]
    keep=[S for S in base if k!=3 or S[-1]+1<=cut(S)]
    assert (len(C),len(base),len(keep))=={3:(200,46,25),4:(65,14,14),5:(40,9,9)}[k]
    assert all(not matrices(tuple(sorted(S[-1]-x for x in S)),5) for S in keep)
    print(k,'peels:',len(C),'arithmetic /',len(base),'span /',len(keep),'exact.')
assert cut((60,61,62,63,64))==59
assert cut((28,29,31,32,62))==42
assert any(i.V==(0,3,7) and i.W==(1,2,1) and (0,7) in i.K for i in catalog((2,3,5,6,7),()))
print('Independent small-window arithmetic and positive literal common-neighbor star controls passed.')
