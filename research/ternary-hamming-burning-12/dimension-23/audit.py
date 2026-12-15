from math import comb
from pathlib import Path
import json,sys
from slice import comps,distribution
n=int(sys.argv[1]); assert n in (23,24)
rows={tuple(p): x for p,x in json.loads(Path(f"H{n}-TRIPLES.json").read_text())}
cpp={}
r=(2*n)//3-5
radius_tail=sum((r+1-i)*comb(n,i)*2**i for i in range(r+1))
for line in Path(f"H{n}-SCOUT.log").read_text().splitlines():
    a=line.split()
    if len(a)!=12 or a[9:11]!=["special","reps"]: continue
    p=tuple(map(int,a[:5]))
    assert p not in cpp
    x,y,z,gap=map(int,a[5:9])
    assert rows[p]==x and gap==x-y-z
    cpp[p]=(x,y,z,gap)
assert set(rows)==set(cpp)
assert min(v[3] for v in cpp.values())>radius_tail
if n==23:
    tail11=sum((12-i)*comb(n,i)*2**i for i in range(12))
    after4=min(x-y for x,y,_,_ in cpp.values())
    assert after4==7281350648 > tail11==7073861382
    print(f"After four balls: {after4} > tail11 {tail11}.")
m=[p for p in comps(n) if p[0]<=7 and p[1]<=8 and p[2]<=9]
full=[max(sum(sum(distribution(x,h)[k:]) for x in m) for h in comps(n)) for k in (11,12)]
assert list(cpp[(0,0,0,0,n)][1:3])==full
print(f"H({n},3) {len(rows)} triple residues and independently evaluated full-distinct maxima {full} agree; min residue {min(v[3] for v in cpp.values())} > tail {radius_tail}.")
