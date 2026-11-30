"""Independently assert completeness and summation of exact transcript rows."""
from collections import Counter
from pathlib import Path
z=Counter()
ids=[]
for f in Path('.').glob('RESULT*.txt'):
    for line in f.read_text().splitlines():
        w=line.split()
        if line.startswith('group inverse A'):
            ids.append(int(w[3]))
            for v in ('ACD','anchored','post','full','dense','strict','unresolved'):
                z[v]+=int(w[w.index(v)+1])
        elif line.startswith('shared C,D right outputs '):
            z['right']+=int(w[4])
            z['outer']+=int(w[8])
            z['controls']+=int(w[-1])
assert sorted(ids)==list(map(int,Path('IDS.txt').read_text().splitlines())), ids
assert z==dict(ACD=4572213411,anchored=1904785135,post=2667428276,
               full=2622378504,dense=113260,strict=44936512,unresolved=0,
               right=969334509,outer=1691413604,controls=1146880),z
print("aggregate:", dict(z))
