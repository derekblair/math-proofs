"""Direct scalar exclusions on the released signed-orbit bank."""
from collections import Counter
from pathlib import Path
from sys import argv

def wht(v):
    a = list(v)
    for step in (1,2,4,8,16,32,64):
        for y in range(128):
            if not y&step:
                a[y],a[y|step]=a[y]+a[y|step],a[y]-a[y|step]
    return a

chart, bank = map(Path, argv[1:])
_, *dat = chart.read_text().split()
f = list(map(int, dat[:64]))*2
A = list(map(int, dat[64:]))+[0]*64
assert wht(f)==A and sum(v!=0 for v in f)==82 and sum(v%3!=0 for v in A)==8
p = {6,-2,-10,-18}
mean = {-18,-14,-10,-6,-2,2,6}
seen=set()
first=Counter()
for line in bank.read_text().splitlines():
    tag,k,z,h,*pts = line.split()
    assert (tag,k,z,h)==('pin','18','64','0')
    active=dict(tuple(map(int,s.split(':'))) for s in pts)
    key=tuple(sorted(active.items()))
    assert len(active)==len(pts)==18 and key not in seen
    seen.add(key)
    assert sum(x<64 for x in active)==13
    assert all(0<=x<128 and s in (-1,1) and s==f[x] for x,s in active.items())
    d=[a-3*t for a,t in zip(A,wht(active.get(x,0) for x in range(128)))]
    assert all(a in p or -a in p for a in d)
    sig=[1 if a in p else -1 for a in d]
    w=wht(sig)
    assert all(abs(v)==16 for v in w[:64]) and not any(w[64:])
    assert all(x>=64 or w[x]==16*s for x,s in active.items())
    # The five inactive occupied nonzero sites lower the 23-site zero
    # capacity to exactly 18. At quota zero the required capacity is 18,
    # so there are no blanks, extra double pairs, or ordinary losses.
    upper=sum(f[x]==0 for x in range(64,128))-sum(x>=64 for x in active)
    floor=(25+20+4*18-8-82)//3
    assert (upper,2*18-2*floor)==(18,18)
    root=[0]*64+[w[x^64]//16*(1 if f[x]==0 else -int(x in active))
                for x in range(64,128)]
    spectrum=wht(root)
    bad=next((y for y in range(64) if spectrum[y]*sig[y] not in mean),None)
    assert bad is not None
    first[spectrum[bad]*sig[bad]]+=1
assert len(seen)==4278
print('zero-loss exact scalar exclusions',len(seen),'first-failure mean histogram',sorted(first.items()))
