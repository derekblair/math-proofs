"""Independent direct-character audit of all completed transverse pins."""
from itertools import combinations
from pathlib import Path
from sys import argv
import numpy as np

base, root = map(Path, argv[1:])
_, *data = base.read_text().split()
F = np.array(list(map(int, data[:64])), dtype=np.int64)
A = np.array(list(map(int, data[64:])), dtype=np.int64)
W = np.array([[1-2*((x&y).bit_count()%2) for y in range(64)]
              for x in range(64)], dtype=np.int64)
assert np.array_equal(2 * W @ F, A)
palette = np.array([6, -2, -10, -18], dtype=np.int64)
mon = [0, *(1<<i for i in range(6)), *((1<<i)|(1<<j) for i,j in combinations(range(6),2))]
E = np.array([[int((x&m)==m) for m in mon] for x in range(64)], dtype=np.int64)
pairs = [(i,j) for i,j in combinations(range(6),2)]
pins = set()
for f in sorted(root.glob('p*-*.result')):
    raw = f.read_text().splitlines()
    label, p, lo, hi, nodes, nn, j, jj, mass, mm, pin, n = raw[-1].split()
    p,n,lo,hi = map(int,(p,n,lo,hi))
    assert (label,nodes,j,mass,pin)==('exact-shard','nodes','joins','mass','pins')
    assert hi==lo+1 and len(raw)==n+1 and p in (13,15)
    if not n:
        continue
    X = np.zeros((n,64),dtype=np.int64);Y=X.copy()
    for index,line in enumerate(raw[:-1]):
        tag,k,z,h,*parts=line.split()
        assert (tag,k,z,h)==('pin','18','64','0')
        pts = dict(tuple(map(int,xy.split(':'))) for xy in parts)
        assert len(parts)==len(pts)==18 and all(0<=i<128 and F[i%64]==s and s in (-1,1)
                                               for i,s in pts.items())
        assert sum(i<64 for i in pts)==p
        key=tuple(sorted(pts.items()))
        assert key not in pins
        pins.add(key)
        for i,s in pts.items(): (X if i<64 else Y)[index,i%64]=s
    u=X@W;v=Y@W
    d=A[None,:]-3*(u+v)
    e=-3*(u-v)
    a=np.isin(d,palette);b=np.isin(d,-palette)
    assert np.all(a^b) and np.array_equal(a,np.isin(e,palette)) and np.array_equal(b,np.isin(e,-palette))
    signs=a.astype(np.int64)-b.astype(np.int64)
    assert np.all((signs*u).sum(axis=1)==8*p)
    bent=signs@W
    assert np.all(np.abs(bent)==8) and np.all((X==0)|(bent==8*X))
    bits = b.astype(np.int64)
    const = bits[:,[0]]
    linear = bits[:,mon[1:7]] ^ const
    quad = np.stack([bits[:,(1<<i)|(1<<j)] ^ bits[:,1<<i] ^ bits[:,1<<j] ^ bits[:,0]
                     for i,j in pairs],axis=1)
    assert np.array_equal((np.hstack((const,linear,quad)) @ E.T)%2,bits)
print(f'{len(list(root.glob("p*-*.result")))} sealed shards; {len(pins)} signed pins independently checked at all 128 frequencies')
