"""Remove only checked impossibility-certificate keys from an immutable mode ledger."""
from pathlib import Path
from sys import argv
k,q,jobs,*cert=argv[1:]
k,q=map(int,(k,q))
J={}
for l in Path(jobs).read_text().splitlines():
    row=tuple(map(int,l.split()))
    assert len(row)==11 and row[0]==q and row[:5]==row[5:10] and row[:5] not in J
    J[row[:5]]=l
C=set()
for p in cert:
    for l in Path(p).read_text().splitlines():
        tag,n,*xs=l.split()
        assert tag in ('separate','lattice') and int(n)==k
        key=tuple(map(int,xs[:5]))
        assert key in J
        C.add(key)
for key,row in J.items():
    if key not in C:print(row)
print(f'K={k} q={q}: retained {len(J)-len(C)} of {len(J)} canonical modes after {len(C)} verified keys.',file=__import__('sys').stderr)
