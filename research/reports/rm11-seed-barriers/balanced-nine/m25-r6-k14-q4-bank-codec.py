"""Column-major lossless signed-pin codec; top position bit encodes a negative sign."""
from pathlib import Path
from struct import pack, unpack
from sys import argv

mode, src, out = argv[1:]
src, out = Path(src), Path(out)
if mode == 'encode':
    rows = []
    for line in src.read_text().splitlines():
        tag, k, z, h, *ss = line.split()
        z,h=int(z),int(h)
        pairs = [tuple(map(int,p.split(':'))) for p in ss]
        xs = [x for x,_ in pairs]
        assert (tag,k)==('pin','14') and 1<=z<128 and h in (0,1)
        assert len(xs)==14 and xs==sorted(set(xs))
        assert all(0<=x<128 and s in (-1,1) for x,s in pairs)
        rows.append([(z<<1)|h, *(x+(128 if s<0 else 0) for x,s in pairs)])
    assert rows
    out.write_bytes(pack('<I',len(rows))+b''.join(bytes(c) for c in zip(*rows)))
elif mode == 'decode':
    b=src.read_bytes()
    n=unpack('<I',b[:4])[0]
    assert n and len(b)==4+15*n
    with out.open('w') as f:
        for a,*ss in zip(*(memoryview(b)[4+i*n:4+(i+1)*n] for i in range(15))):
            xs=[x&127 for x in ss]
            assert a>=2 and xs==sorted(set(xs))
            print('pin',14,a>>1,a&1,*(f'{x&127}:{-1 if x>=128 else 1}' for x in ss),file=f)
else:
    raise ValueError(mode)
