from pathlib import Path
from collections import defaultdict
from ast import literal_eval
from sys import stdin,argv
D=Path(argv[1]);D.mkdir(exist_ok=True)
M=defaultdict(dict)
for l in stdin:
    if l.startswith('w '):
        k=int(l.split()[3]);continue
    _,r,s,u,d,v=l.strip().split(' ',5);r,s,u=map(int,(r,s,u))
    if s<4:continue
    pmin=4 if r==5 and k==12 else 2 if (r,u)==(2,32) else 1 if (r,u) in ((1,64),(3,48)) else 0
    for p,kp,wp,sp in literal_eval(v):
        M[sp].setdefault((kp,wp),[]).append((k,r,s,u,p,pmin))
for sp,V in M.items():
    f=D/f'opp{sp}'
    f.with_suffix('.targets').write_text(''.join(f'{k} {w}\n' for k,w in sorted(V)))
    f.with_suffix('.caps').write_text(''.join(f'{k} {w} {min(k,max(t[4]-t[5] for t in q))}\n' for (k,w),q in sorted(V.items())))
    with f.with_suffix('.geo.targets').open('w') as out:
        for (k,w),Q in sorted(V.items()):
            for K,r,l,u,p,pmin in sorted(set(Q)):
                print(k,w,r,u,p,file=out)
    print(sp,len(V))
