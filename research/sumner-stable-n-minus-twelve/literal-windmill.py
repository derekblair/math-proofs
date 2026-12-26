"""Match a reported canonical center-normalized tree to the pinned Hall family."""
import json, re, sys
from pathlib import Path

def assemble(demand):
    n=sum(demand)+len(demand)+2
    r=len(demand)
    A=[[] for _ in range(n)]
    def arc(u,v):
        A[u].append((v,1)); A[v].append((u,-1))
    t=r+1
    for c,q in enumerate(demand):
        arc(r,c) # reversal: common center now a source
        for _ in range(q):
            arc(t,c)
            t+=1
    arc(0,t)
    assert t==n-1
    def code(v,p):
        return '('+''.join(sorted(('-+'[(s+1)//2])+code(w,v) for w,s in A[v] if w!=p))+')'
    return code(0,-1), A

matches={}
for a in range(1,6):
    for b in range(a,6):
        for c in range(b,6):
            if a+b+c!=7: continue
            d=(10,a,b,c)
            key,A=assemble(d)
            matches[key]=(d,A)
rows={}
for p in Path('.').glob('s*.log'):
    for line in p.read_text().splitlines():
        if '"event":"residue"' in line:
            x=json.loads(line)
            if x['key'] in matches:
                d,A=matches[x['key']]
                print(f"{x['key']}: reversal of Hall windmill {d}",file=sys.stderr)
                rows[x['key']]={**x,'A':A,'demands':d}
Path('LIVE-HALL-RESIDUES.json').write_text(json.dumps(list(rows.values()),indent=2))
