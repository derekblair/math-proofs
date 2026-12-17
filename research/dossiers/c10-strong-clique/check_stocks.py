from pathlib import Path

def paired_upper(m, line, cap):
    old, new = line.split(';')
    marker, z, *g = old.split()
    assert marker == 'A'
    d = [int(x).bit_count() for x in g]
    assert len(d) == 2*m
    if max(d) > cap:
        return None
    masks = [tuple(map(int, t.split(':'))) for t in new.split()]
    assert all(0 < p and p & a == p for a, p in masks)
    full = (1 << (2*m)) - 1
    assert all(a & full == a for a, _ in masks)
    eligible_rooms = sum(1 << i for i, di in enumerate(d) if di < cap)
    admitted = [(a,p) for a,p in masks if a.bit_count() <= cap and a & eligible_rooms == a]
    active = 0
    for _, p in admitted:
        active |= p
    room = [cap-di if active >> i & 1 else 0 for i,di in enumerate(d)]
    return int(z) + sum(max(room[i], room[i+1],
        2*any(p & (3 << i) == (3 << i) for _,p in admitted))
        for i in range(0,2*m,2))

for m, size in [(7,2793),(8,22)]:
    rows = Path(f'charts{m}.txt').read_text().splitlines()
    assert len(rows) == size
    for cap in range(9,17):
        upper = [paired_upper(m,r,cap) for r in rows]
        exc = [i for i,v in enumerate(upper) if v is not None and v > 9*cap-36]
        assert exc == ([0,1,246,269,856,960] if cap == 9 and m == 7 else [0] if m == 7 else [])
        if m == 7 and cap == 9:
            Path('cap9-roster.txt').write_text(''.join(str(i)+' '+rows[i].split(';')[0].split(' ',2)[2]+chr(10) for i in exc))
        print('pairs',m,'cap',cap,'charts',size,'feasible',sum(v is not None for v in upper),
              'paired-stock exceptions',exc)
    assert max(2*m, max(int(x).bit_count()+1 for r in rows
        for x in r.split(';')[0].split()[2:])) <= 16
