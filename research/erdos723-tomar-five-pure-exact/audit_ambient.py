from pathlib import Path
from re import fullmatch
d=Path(__file__).parent
counts=[]
assert {p.name for p in (d/'ambient-logs').glob('*.log')} == {f'{i:02}.log' for i in range(1,16)}
for i in range(1,16):
    f=d/'ambient-logs'/f'{i:02}.log'
    a=f.read_text().splitlines()
    assert len(a)==2 and a[0]=='LINES 1010'
    m=fullmatch(r'DONE ([1-9][0-9]*) 0',a[1])
    assert m,(i,a)
    counts.append(int(m[1]))
print('15 ambient charts complete; nodes',sum(counts),'; zero emitted covers')
