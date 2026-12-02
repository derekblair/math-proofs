from ast import literal_eval
from pathlib import Path
paths=sorted(Path('shards').glob('s*.log'))
assert len(paths)==74
rows=[]
for p in paths:
 for row in p.read_text().splitlines():
  assert not row.startswith('SURVIVES '), row
  tup,out,n=row.rsplit(' ',2)
  assert out=='False', row
  rows.append((literal_eval(tup),int(n)))
domains=sorted((tuple(map(int,line.split()[:5])) for line in Path('STRONG.txt').read_text().splitlines()),key=lambda S:(S[-1],S[:-1]))
assert [S for S,_ in rows]==domains and len(rows)==1469 and len(set(domains))==1469
for S,n in rows:print(S,'False',n)
