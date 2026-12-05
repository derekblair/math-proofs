from pathlib import Path
from verify import parse

n,m,N=20,30,510489
hard=set(Path('remaining20.g6').read_text().splitlines())
assert len(hard)==26
sizes=set(i*(N-1)//37 for i in range(38))
rows=[]
with open('labels20.txt') as f:
    for i,row in enumerate(f):
        g,*L=row.split()
        if i in sizes or g in hard:
            L=list(map(int,L))
            num,E=parse(g);assert num==n and len(E)==m
            rows.append((L,[32*a+b for a,b in E]))
assert len(rows)==64
s='import GracefulMask\nopen CubicGraceful\nset_option maxHeartbeats 0\n'
s+='def Order20Control : List (List Nat × List Nat) := [\n'+',\n'.join(str(x) for x in rows)+']\n'
s+='theorem order20Control : FastAllCertified 20 30 Order20Control = true := by decide +kernel\n'
s+='theorem order20Sound : ∀ p ∈ Order20Control, RawCertified 20 30 p.1 p.2 := fast_all_sound order20Control\n#print axioms order20Sound\n'
Path('Rows20Control.lean').write_text(s)
