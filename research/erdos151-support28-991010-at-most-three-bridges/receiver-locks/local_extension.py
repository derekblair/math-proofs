"""Independent color extension test for five degree-nine receiver charts."""
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
import json,sys
fp=Path(sys.argv[1])
def edge(W,i,j):return W[i]>>j&1
def polar(W):
    H=[i for i,w in enumerate(W) if w.bit_count()==4]
    return not any((W[i]&W[j]).bit_count()>=4 for i,j in combinations(H,2))
def check():
    yes=Counter();bad=Counter()
    for k,t in enumerate(json.loads(fp.read_text())['types']):
        W=t['adj']; mt=t['maxThreshold']
        if (mt!='inf' and mt<=4) or not polar(W):continue
        for i,j in combinations(range(9),2):
            if W[i].bit_count()!=2 or W[i]!=W[j]:continue
            a,b=[v for v in range(9) if edge(W,i,v)]
            assert not edge(W,a,b)
            vs=tuple(v for v in range(9) if v not in [i,j])
            es=tuple((u,v) for u,v in combinations(vs,2) if edge(W,u,v))
            masks=[]
            allcolors=(1<<len(es))-1
            for z in range(1<<9):
                if z>>i&1 or z>>j&1 or ((z>>a)^(z>>b))&1:continue
                zero=one=0
                for q,(u,v) in enumerate(es):
                    if ((z>>u)&1)==((z>>v)&1):
                        if z>>u&1:one|=1<<q
                        else:zero|=1<<q
                masks.append((zero,one))
            blocked=[]
            for e in range(1<<len(es)):
                if not any(not (zero&(~e)|one&e) for zero,one in masks):
                    blocked.append(e)
            kind=tuple(sorted((W[a].bit_count(),W[b].bit_count())))
            print(k,(i,j),(a,b),kind,'edges',len(es),'admissible',(1<<len(es))-len(blocked),'blocked',len(blocked),blocked[:8])
            bset=set(blocked)
            autos=[]
            for w in permutations(vs):
                phi=dict(zip(vs,w))
                if {phi[a],phi[b]}!={a,b}:continue
                if not all(edge(W,u,v)==edge(W,phi[u],phi[v]) for u,v in combinations(vs,2)):continue
                autos.append(tuple(es.index(tuple(sorted((phi[u],phi[v])))) for u,v in es))
            canon=lambda m:min(
                min(z,z^allcolors) for z in (
                    sum(((m>>u)&1)<<v for u,v in enumerate(perm)) for perm in autos))
            cb=sorted({canon(m) for m in bset})
            fixed=[es[j] for j in range(len(es)) if all((m^(1<<j)) not in bset for m in bset)]
            maxrepair=max(min((m^n).bit_count() for n in range(1<<len(es)) if n not in bset) for m in bset)
            hr=Counter(sum((m^(1<<q)) not in bset for q in range(len(es))) for m in bset)
            print('    automorphisms',len(autos),'obstruction orbits',cb,
                  'always-repair edges',fixed,'radius',maxrepair,'one-edge exits',dict(sorted(hr.items())))
            yes[kind]+=(not blocked);bad[kind]+=bool(blocked)
    print(yes,bad)
if __name__=='__main__':check()
