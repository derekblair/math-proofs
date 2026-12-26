from pathlib import Path
from sys import argv
from collections import defaultdict
group=[tuple(map(int,l.split())) for l in Path(argv[1]).read_text().splitlines()]
duals=[]
for g in group:
    assert sorted(g)==list(range(64))
    inv=[g.index(x) for x in range(64)]
    duals.append([sum(1<<b for b in range(6) if (z&inv[1<<b]).bit_count()&1)
                  for z in range(64)])
modes=defaultdict(list)
for l in Path(argv[2]).read_text().splitlines():
    tag,q,z,h,p,a=l.split()
    assert tag=='mode'
    q,z,h,p,a=map(int,(q,z,h,p,a))
    key=(q,64,0,p,a) if z>=64 else (q,min(g[z] for g in duals),h,p,a)
    modes[key].append((q,z,h,p,a))
for key,v in sorted(modes.items()):
    q,z,h,p,a=min(v)
    print(q,z,h,p,a,*key,len(v))
print(f'canonical modes {len(modes)}; transverse {sum(k[1]==64 for k in modes)}',file=__import__('sys').stderr)
