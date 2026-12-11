"""Lossless orbit bank codec for fixed signs and exactly fourteen occupied sites."""
from pathlib import Path
from struct import pack,unpack
from sys import argv

mode,base,src,out=argv[1:]
base,src,out=map(Path,(base,src,out))
F=list(map(int,base.read_text().split()[1:65]))*2
if mode=='encode':
    rows=[]
    for l in src.read_text().splitlines():
        tag,k,z,h,*s=l.split();z,h=int(z),int(h)
        P=[tuple(map(int,t.split(':'))) for t in s]
        assert (tag,k)==('pin','14') and 1<=z<128 and h in (0,1)
        X=[x for x,t in P]; assert len(X)==14 and X==sorted(set(X))
        assert all(0<=x<128 and F[x] in (-1,1) and F[x]==t for x,t in P)
        rows.append([(z<<1)|h,*X])
    assert rows
    out.write_bytes(pack('<I',len(rows))+b''.join(bytes(c) for c in zip(*rows)))
elif mode=='decode':
    b=src.read_bytes()
    n=unpack('<I',b[:4])[0];assert n and len(b)==4+15*n
    C=[memoryview(b)[4+i*n:4+(i+1)*n] for i in range(15)]
    with out.open('w') as f:
        for row in zip(*C):
            a,*X=row; assert a>=2 and X==sorted(set(X)) and all(0<=x<128 and F[x] for x in X)
            print('pin',14,a>>1,a&1,*(f'{x}:{F[x]}' for x in X),file=f)
else:raise ValueError(mode)
