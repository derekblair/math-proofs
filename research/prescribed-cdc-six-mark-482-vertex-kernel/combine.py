from pathlib import Path
a=[int(s.split()[1]) for s in Path('STATE.log').read_text().splitlines()[1:]]
assert len(a)==71 and all(25*v<=225+82*p for p,v in enumerate(a))
rows=[]
for m,b in ((2,70),(3,60),(4,55),(5,50),(6,40),(7,31),(8,25),(9,20),(10,19)):
    v=[0]+[-10000]*b
    for _ in range(2*m-3):
        v=[max(v[p-k]+a[k] for k in range(p+1)) for p in range(b+1)]
    exact_shaft=max(v)
    envelope=(225*(2*m-3)+82*b)//25
    assert exact_shaft <= envelope
    exact=2*(2*m-2+exact_shaft)+2
    n=2*(2*m-2+envelope)+2
    rows.append((exact,n))
    print(m,b,exact_shaft,exact,n)
assert max(x for x,y in rows)==max(y for x,y in rows)==482
