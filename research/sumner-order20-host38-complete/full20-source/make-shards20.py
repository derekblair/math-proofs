#!/usr/bin/env python3
from pathlib import Path
import sys
C=[list(map(int,x.split())) for x in Path(sys.argv[1]).read_text().splitlines() if not x.startswith('TOTAL')]
assert len(C)==18
width=int(sys.argv[2])
def centerkey(A):
    def tree(u,p=-1):
        return '('+''.join(sorted(tree(w,u) for w in A[u] if w!=p))+')'
    U=set(range(20))
    while len(U)>2:U={u for u in U if sum(w in U for w in A[u])>1}
    return min(tree(u) for u in U)
out=Path('shards');out.mkdir(exist_ok=True)
tasks=[]
for l,expected,*_ in C:
    if not 9<=l<=17:continue
    lines=Path(f'SK{l}.txt').read_text().splitlines(keepends=True)
    assert len(lines)==expected
    seen=set(); counts=[]
    for row in lines:
        ed=list(map(int,row.split())); assert len(ed)==38
        A=[[] for _ in range(20)]
        for a,b in zip(ed[::2],ed[1::2]):
            assert 0<=a<b<20 and b not in A[a]
            A[a].append(b);A[b].append(a)
        q=[0];V={0}
        for x in q:
            for y in A[x]:
                if y not in V:V.add(y);q.append(y)
        assert len(V)==20 and sum(len(x)==1 for x in A)==l
        key=centerkey(A);assert key not in seen;seen.add(key)
        H=20-l
        m=1<<(H-2) if H>=2 else 19
        if H>=2:
            for u in range(20):
                if len(A[u])>1:m*=1+sum(len(A[v])==1 for v in A[u])
        counts.append(m)
    if 9<=l<=17:
        for a in range(0,len(lines),width):
            b=min(a+width,len(lines)); f=out/f'L{l}-{a:05}.txt'
            with f.open('w') as q:q.writelines(lines[a:b])
            groups=sum(counts[a:b])
            # prioritize larger leaf bands alongside the scarce high leaves
            tasks.append((groups,l,a,b,str(f)))
    print(l,len(lines),sum(counts),flush=True)
with open('SHARDS.tsv','w') as f:
    for g,l,a,b,p in sorted(tasks,reverse=True):
        f.write(f'{l}\t{a}\t{b}\t{g}\t{p}\n')
