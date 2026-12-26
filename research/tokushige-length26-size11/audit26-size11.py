import re
from pathlib import Path
for w,keys,total in [(10,560,14851136),(9,560,37088248),(8,680,41118804)]:
 C=dict(tuple(map(int,t.split())) for t in Path(f'COUNT26-11x{w}.log').read_text().splitlines())
 assert set(C)==set(range(keys)) and sum(C.values())==total
 assert len(Path(f'KEYS26-11x{w}.txt').read_text().splitlines())==keys
 for i,n in C.items():
  t=Path(f'check26-11x{w}',f'{i}.log').read_text().strip()
  assert re.fullmatch(fr'key {i} pairs {n} six {n} residual 0 digest \d+',t), (i,t)
 print(f'width 11x{w}: {keys} exact keys, {total} ordered pairs, literal neutral six on every pair')
