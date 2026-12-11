from pathlib import Path
import re
import classify as c
chart={}
for l in Path('CHART.txt').read_text().splitlines():
 g,w,n,z,key=l.split()
 if int(key)==24:
  a=tuple(map(int,z)); b=tuple(map(int,w))
  assert a[0]==0 and all(a[x]==a[x+3] for x in (1,2,3))
  assert a in c.orbit(b) and c.gtype(b)==g and len(c.orbit(b))==int(n)
  assert w not in chart or chart[w]==int(n)
  chart[w]=int(n)
assert len(chart)==27 and sum(chart.values())==2250
assert list(map(int,Path('KEYS.txt').read_text().splitlines()[24].split()))==[0]*9
rows=[tuple(map(int,l.split())) for l in Path('KEY24.roster').read_text().splitlines()]
assert rows==[(i,min(i+6000,42382)) for i in range(0,42382,6000)]
total=0
for i,j in rows:
 b=Path('neutral-key24',f'{i}-{j}.log').read_text().strip()
 p=re.fullmatch(fr'key 24 range {i} {j} pairs (\d+) six (\d+) residual 0 digest \d+',b)
 assert p and p[1]==p[2] and not Path('neutral-key24',f'{i}-{j}.surv').read_bytes()
 total+=int(p[1])
assert total==6756398
print(f'{len(chart)} whole signed orbits, {sum(chart.values())} labeled phases; {total} ordered bucket pairs have literal neutral six in {len(rows)} exact ranges.')
