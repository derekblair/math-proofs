from pathlib import Path
from ast import literal_eval
from collections import defaultdict
from sys import argv,stdin
D=Path(argv[1]);r=int(argv[2]);e=r-8
f=f'opp{r}';B=D/f
M={k:sorted(set(V)) for k,V in (literal_eval(x) for x in B.with_suffix('.manifest').read_text().splitlines())}
Q=defaultdict(list)
for l in stdin:
    a=l.split();mask=int(a[-1].split('=')[1])
    if not mask:continue
    k,w=[int(x.split('=')[1]) for x in a[-3:-1]]
    V=[v for j,v in enumerate(M[k,w]) if mask>>j&1]
    cap=min(k,max(v[4]-v[5] for v in V))
    Q[k,w,cap].append(' '.join(a[:2*e])+f' {k}')
for (k,w,cap),rows in sorted(Q.items()):
    b=str(B)+f'.pin.{k}.{w}.{cap}'
    Path(b+'.in').write_text(''.join(r+'\n' for r in rows))
    Path(b+'.cap').write_text(f'{k} {w} {cap}\n')
    print(b,len(rows))
