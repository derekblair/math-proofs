from pathlib import Path
from collections import defaultdict
from ast import literal_eval
from sys import stdin,argv
D=Path(argv[1]);D.mkdir(exist_ok=True)
M=defaultdict(dict)
for l in stdin:
    k,L=l.strip().split(' ',1);k=int(k)
    for r,s,u,mode in literal_eval(L):
        if s not in (6,7):continue
        pmin=4 if (r,s,k)==(5,6,12) else 1 if (r,u)==(3,48) else 0
        for p in range(pmin,20-k):
            kp,wp,sp=19-k-p,147-3*p-u,21-s
            M[sp].setdefault((kp,wp),[]).append((k,r,s,u,p,pmin,mode))
for sp,V in M.items():
    b=D/f'opp{sp}'
    b.with_suffix('.targets').write_text(''.join(f'{k} {w}\n' for k,w in sorted(V)))
    b.with_suffix('.manifest').write_text(''.join(str(x)+'\n' for x in sorted(V.items())))
    with b.with_suffix('.geo.targets').open('w') as f:
        for (kp,wp),T in sorted(V.items()):
            for k,r,s,u,p,pmin,mode in sorted(set(T)):print(kp,wp,r,u,p,file=f)
