#!/usr/bin/env python3
"""Use signed automorphism orbits on complete, zero-pair key budgets."""
import importlib.util
import re,sys
from pathlib import Path
from collections import Counter

P=Path(__file__).with_name("rank-eight-d160-prefix-affine-orbits.py")
s=importlib.util.spec_from_file_location("group",P)
g=importlib.util.module_from_spec(s);s.loader.exec_module(g)
s=Path(sys.argv[1]).read_text()
data=list(map(int,sys.argv[3:]));assert len(data)%2==0
rows=re.findall(r'^BUDGET p=0 up=[0-9]+ pos=[0-9]+ size=([0-9]+) (.+)$',s,re.M)
caps=re.findall(r'^p=0 budget=([0-9]+) means=([0-9]+)$',s,re.M)
assert len(caps)==1 and caps[0]==(str(len(rows)),'0')
sets=set()
for k,A in rows:
 P0=tuple(sorted(int(z.split(':')[0]) for z in A.split()))
 assert len(P0)==len(set(P0))==int(k)
 sets.add(P0)
G=g.aut([0,1,2,4,8,16,32,64,*data[::2]],[1]*8+data[1::2])
left=set(sets)
keys=[]
size=Counter()
for x in sorted(sets):
 if x not in left:continue
 orbit={tuple(sorted(f[z] for z in x)) for f in G}
 assert x in orbit
 k=len(left&orbit)
 assert k==len(sets&orbit)
 size[k]+=1
 left-=orbit
 keys.append(x)
assert sum(k*n for k,n in size.items())==len(sets)
print('budget',len(rows),'distinct',len(sets),'automorphisms',len(G),'orbits',len(keys))
print('observed orbit sizes',sorted(size.items()))
Path(sys.argv[2]).write_text(''.join(' '.join(map(str,x))+'\n' for x in keys))
