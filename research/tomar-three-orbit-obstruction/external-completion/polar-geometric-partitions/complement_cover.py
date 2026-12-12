from collections import defaultdict
from itertools import combinations
from pathlib import Path
from sys import argv
C=[tuple(map(int,line.split())) for line in Path('cocliques.txt').read_text().splitlines()]
D=defaultdict(list)
for i,c in enumerate(C,1):
    for E in combinations(c,2):D[E].append(i)
assert len(D)==4680 and set(map(len,D.values()))=={52}
a=len(C); F=[]
for z in D.values():
    F.append(z)
    y=list(range(a+1,a+len(z)));a+=len(y)
    F.extend(([-z[0],y[0]],[-z[-1],-y[-1]]))
    for i in range(1,len(z)-1):
        F.extend(([-z[i],y[i]],[-y[i-1],y[i]],[-z[i],-y[i-1]]))
if len(argv)>1:F.append([int(argv[1])+1])
print('p cnf',a,len(F))
for c in F:print(*c,0)
