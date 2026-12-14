#!/usr/bin/env python3
"""Exact enumeration of connected zero-energy single-vertex gauge components."""
from pathlib import Path
from collections import deque
from check_controls import local_graph
import json
E,Q=local_graph(8)
B=[0]*256
for i,(x,y) in enumerate(E):
    B[x]|=1<<i
    B[y]|=1<<i
I={e:i for i,e in enumerate(E)}
initial=[]
for p in ('sources.json','type-b-sources.json'):
    initial.extend(sum(1<<I[tuple(e)] for e in a) for a in json.loads(Path(p).read_text()))
visited=set()
extra=[]
for k,S in enumerate(initial):
    if S in visited:
        print('source',k,'already covered')
        continue
    seen={S}
    todo=deque([S])
    while todo:
        v=todo.popleft()
        flips=[u for u in range(256) if (B[u]&v).bit_count()==4]
        assert len(flips)<=2
        for u in flips:
            w=v^B[u]
            assert w.bit_count()==682
            if w not in seen:
                seen.add(w);todo.append(w)
    assert not (seen&visited)
    for v in sorted(seen-set(initial)):
        X=[e for i,e in enumerate(E) if v>>i&1]
        Y=set(X)
        assert all(len(q&Y) in (1,3) for q in Q)
        extra.append(X)
    print('source',k,'component size',len(seen))
    visited.update(seen)
Path('gauge-extra.json').write_text(json.dumps(extra))
with Path('GAUGE.in').open('w') as f:
    print(len(extra),file=f)
    for a in extra:
        print(len(a),file=f)
        for e in a: print(*e,file=f)
