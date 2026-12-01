from pathlib import Path
from collections import Counter
B=Path('breaks.txt').read_text().splitlines()
rows=[tuple(map(int,l.split())) for l in Path('pilot-scopes').read_text().splitlines()]
assert len(rows)==len(set(rows))==18
state=Counter();by=Counter()
for k,m in rows:
 r=int(B[k][m]);D=Path('pilot')/f'{k}-{m}'
 code=int(D.with_suffix('.exit').read_text())
 out=D.with_suffix('.log').read_text().strip()
 if code==0:
  info=out.split();assert info[:3]==list(map(str,(k,m,r))) and info[3]=='closed' and info[-1]=='None'
  s='closed';print(out,'gaps',B[k])
 else:
  assert code==124 and not out
  s='timeout';print(k,m,r,s)
 state[s]+=1;by[r,s]+=1
print('total',sorted(state.items()))
print('by span',sorted(by.items()))
assert state=={'closed':5,'timeout':13}
