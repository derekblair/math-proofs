import json
from collections import Counter
from itertools import combinations
from pathlib import Path
r=json.loads(Path('tokushige-31-all-heavy-control.log').read_text())
def digits(x):
    r=[0]
    for _ in range(4):r.append(x%3);x//=3
    assert x==0
    return r
assert len(r['completions'])==2
for c in r['completions']:
    raw=[t for t,n in c['support'] for _ in range(n)]
    x=[digits(t) for t in raw]
    assert len(x)==31
    for a,b in combinations(range(5),2):
        h=Counter((d[b]-d[a])%3 for d in x);assert [h[i] for i in range(3)]==[11,10,10]
    ix=[i for i,_ in c['witness']]
    assert len(set(ix))==len(ix)==6 and all(0<=i<31 for i in ix)
    assert [[raw[i],j] for i,j in c['witness']]==c['witnessTypes']
    for a in range(5):
        assert sorted((m-x[i][a])%3 for i,m in c['witness'])==[0,0,1,1,2,2]
print('Two 31-column terminal profiles and both literal neutral blocks verified.')
