from pathlib import Path

def paired_upper(m,line,cap):
    old,new=line.split(';')
    _,z,*g=old.split()
    d=[int(x).bit_count() for x in g]
    assert len(d)==2*m and max(d)<cap
    M=[tuple(map(int,t.split(':'))) for t in new.split()]
    assert all(a.bit_count()<=cap for a,p in M)
    room_mask=0
    for _,p in M:room_mask|=p
    room=[cap-di if room_mask>>i&1 else 0 for i,di in enumerate(d)]
    return int(z)+sum(max(room[i],room[i+1],2*any(p&(3<<i)==3<<i for _,p in M))
        for i in range(0,2*m,2))

for m,want in [(7,2793),(8,22)]:
    rows=Path(f'charts{m}.txt').read_text().splitlines()
    assert len(rows)==want
    upper=[paired_upper(m,r,19) for r in rows]
    excess=[i for i,v in enumerate(upper) if v>9*19-36]
    assert excess==([0] if m==7 else [])
    print('pairs',m,'charts',want,'paired-stock exceptions at 19',excess)
