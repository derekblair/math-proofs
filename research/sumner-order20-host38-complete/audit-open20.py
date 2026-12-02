#!/usr/bin/env python3
"""Check all terminal literal origins, exact signed keys and independent score support."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from collections import Counter
import json,hashlib,sys,os
K=SourceFileLoader('independent-score20','hall-heart20-control.py').load_module()
P=Path(sys.argv[1]); f=Path(sys.argv[2]); tall=Counter(); T={}
R={(int(l),int(a)):(int(b),int(g),s) for l,a,b,g,s in (z.split() for z in (P/'SHARDS.tsv').read_text().splitlines())}
mode=os.environ.get('N20_AUDIT_KEY','batch')
assert mode in {'batch','cold'}
seen=set();global_ids=set()
for x in map(json.loads,f.read_text().splitlines()):
    l,a,i,j,m=x['leaf'],x['start'],x['i'],x['global_shape'],x['m']
    b,g,s=R[l,a]
    assert a+i==j and 0<=i<b-a and 0<=m<1<<19
    q=(l,j,m);assert q not in global_ids;global_ids.add(q)
    if l not in T:T[l]=(P/f'SK{l}.txt').read_text().splitlines()
    S=T[l][j]
    assert (P/s).read_text().splitlines()[i]==S
    D=P/f'runs/L{l}-{a}';M=json.loads((D/'manifest.json').read_text())
    assert M['status']=='PREFIX-VERIFIED' and M['leaf']==l and (M['start'],M['stop'])==(a,b)
    for fname,rec in ('open.ndjson',None),('narrow.txt',f'{i} {m}'):
        qdata=(D/fname).read_bytes()
        assert hashlib.sha256(qdata).hexdigest()==M['artifacts_sha256'][fname]
        if rec is None:
            assert any((r['i'],r['m'],r['key'])==(i,m,x['key']) for r in map(json.loads,qdata.splitlines()))
        else:assert rec.encode() in qdata.splitlines()
    E=list(map(int,S.split()));A=K.tree(S,m);G=[[] for _ in A]
    for u,v in zip(E[::2],E[1::2]):G[u].append(v);G[v].append(u)
    assert sum(len(a)==1 for a in A)==l
    H=[u for u,a in enumerate(A) if len(a)>1]
    first=next((u,v) for u in H for v in G[u] if v in H and u<v)
    assert A[first[0]][first[1]]==1 # generated first heart-edge sign
    for u in H:
        ss=[A[u][v] for v in G[u] if len(G[v])==1]
        assert ss==sorted(ss)  # generator's interchangeable-leaf grouping
    def code(v,p,flip):
        return '('+''.join(sorted(('+' if (d==1)^flip else '-')+code(w,v,flip) for w,d in A[v].items() if w!=p))+')'
    C=set(range(20))
    while len(C)>2:C={u for u in C if sum(v in C for v in G[u])>1}
    center=min(code(u,-1,f) for u in C for f in (False,True))
    allkey=min(code(u,-1,f) for u in range(20) for f in (False,True))
    assert (center if mode=='batch' else allkey)==x['key'] and allkey not in seen;seen.add(allkey)
    U=K.spectrum(A)
    if not U:
       shape='score-impossible'
    else:
       maxh=max(sum(v in H for v in G[w]) for w in H)
       aa=[u for u in H if any(v not in H for v in A[u])]
       shape='path' if maxh<=2 else 'star' if maxh==len(H)-1 else f'branch-degree{maxh}'
       anti=all(len(set(A[u].values()))<=1 for u in range(20))
       shape+=f"/p={len(aa)}"+('/anti' if anti else '')
    tall[(l,shape)]+=1
    if len(U):print(l,j,m,'scores',U,'heart',shape)
    else:print(l,j,m,shape)
print('every open exact provenance',len(global_ids),'PASS')
for (l,s),count in sorted(tall.items()):print('class',l,s,count)
