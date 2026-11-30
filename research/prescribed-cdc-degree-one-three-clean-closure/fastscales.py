from pathlib import Path
from collections import Counter
from itertools import product
import json
total=Counter(); rows=[]
for line in Path('corner-tables.txt').read_text().splitlines():
 if '|' not in line:continue
 raw,E=line.split('|'); C=list(map(int,raw.split())); assert len(C)==512
 if max(C)<25600: continue
 n=Counter()
 def rec(k,V,w,h):
    if max(V)<25600*4**h:return
    if not k:
        n[h]+=1;rows.append((E.split(),tuple(w)));return
    A=V[::2];B=V[1::2]
    rec(k-1,A,w+[0],h);rec(k-1,B,w+[1],h)
    rec(k-1,[a+3*b for a,b in zip(A,B)],w+[2],h+1)
    rec(k-1,[2*a+2*b for a,b in zip(A,B)],w+[3],h+1)
 rec(9,C,[],0)
 print('risk endpoints',dict(n))
 total+=n
print('overall endpoints',dict(total))
S=sorted({(tuple(E),tuple(min(x,2) for x in w)) for E,w in rows})
print('typed risks',dict(Counter(w.count(2) for _,w in S)))
Path('riskyflags.json').write_text(json.dumps(S)+'\n')
