"""Independent logical check of the weighted K11 RUP certificate."""
import json, gzip
from itertools import combinations
from pathlib import Path
pairs=list(combinations(range(11),2))
core=json.loads(Path("weighted-cycle-core-11.json").read_text())
assert core["n"]==11
def mask(clause):
    p=n=0
    for a in clause:
        assert 1<=abs(a)<=56
        if a>0:p|=1<<(a-1)
        else:n|=1<<(-a-1)
    assert not p&n
    return p,n
expected=[(i,56) for i in range(1,56)]+[(56,),(1,)]
for c in core["cycles"]:
    assert len(set(c))==len(c) and 6<=len(c)<=11
    adj={}
    for e in c:
        assert 0<=e<55
        u,v=pairs[e]
        adj.setdefault(u,set()).add(v)
        adj.setdefault(v,set()).add(u)
    assert len(adj)==len(c) and all(len(a)==2 for a in adj.values())
    x=next(iter(adj)); visited={x}; position=0; order=[x]
    while position<len(order):
        for y in adj[order[position]]:
            if y not in visited:
                visited.add(y);order.append(y)
        position+=1
    assert len(visited)==len(c)
    for t in combinations(c,12-len(c)):
        expected.append(tuple((-(e+1) if e in t else e+1) for e in c))
idx=list(map(int,Path("weighted-11-provenance.txt").read_text().split()))
assert idx==sorted(set(idx)) and all(1<=i<=len(expected) for i in idx)
db=[None]+[mask(expected[i-1]) for i in idx]
steps=0; done=False
with gzip.open("weighted-11-small.lrat.gz","rt") as f:
    for line in f:
        assert not done, "data after empty clause"
        words=list(map(int,line.split()))
        assert words[0]==len(db) and words[-1]==0
        sep=words.index(0)
        p,n=mask(words[1:sep])
        true,false=n,p
        hints=words[sep+1:-1]
        assert hints
        for j,cid in enumerate(hints):
            assert 0<cid<len(db)
            x,y=db[cid]
            assert not (x&true or y&false)
            u=(x|y)&~(true|false)
            if j==len(hints)-1:
                assert not u
            else:
                assert u and not u&(u-1)
                if x&u:true|=u
                else:false|=u
        db.append((p,n));steps+=1
        done=not (p|n)
assert done
print(f"weighted K11 certificate: {len(idx)} justified input clauses, {steps} RUP additions, empty clause")
