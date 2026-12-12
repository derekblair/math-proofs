"""Row/cap proof routing with early paired-stock leaves.
Incompatibility of two active contact types supplies the checked cut.
This only emits a draft route; each witness still needs Lean replay.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys

source=Path(__file__).with_name('k4_simplified.py').read_text()
exec(source[:source.index('rows = ')])
rows=Path(sys.argv[1]).read_text().splitlines()
plans=[]
stats=Counter()
def cycle_witness(g,a,b):
    h=[g[i] | (((a>>i)&1)<<8) | (((b>>i)&1)<<9) for i in range(8)]+[a,b]
    def visit(v,rem,seq):
        if len(seq)==8:
            return seq if h[v]>>9&1 else None
        for x in bits(h[v]&rem):
            if ch:=visit(x,rem^(1<<x),seq+[x]):
                return ch
    p=visit(9,511,[9])
    return sum(v<<(4*i) for i,v in enumerate(p)) if p else 0
for row,line in enumerate(rows):
    g=list(map(int,line.split(';')[0].split()[2:]))
    z=len(candidate_edges(g)); ds=[v.bit_count() for v in g]
    opts=list(relevant_masks(g))
    for delta in range(max(6,max(ds)),11):
        bnd=23 if delta==6 else 7*delta-21
        cap=[delta-v for v in ds]
        dom=[(a,p) for a,p,d in opts if d<=delta]
        if pair_budget(z,cap,dom)<=bnd: continue
        if row==0: continue
        pair_w={}
        ban=[0]*len(dom)
        singleton=set()
        for i,(a,_) in enumerate(dom):
            sw=cycle_witness(g,a,a)
            assert bool(sw)==bool(c8pair(g,a,a))
            if sw: singleton.add(a); pair_w[i,i]=sw
        for i,j in combinations(range(len(dom)),2):
            a,b=dom[i][0],dom[j][0]
            pw=cycle_witness(g,a,b)
            assert bool(pw)==bool(c8pair(g,a,b))
            if pw:
                pair_w[i,j]=pw
                pair_w[j,i]=cycle_witness(g,b,a)
                assert pair_w[j,i]
                ban[i]|=1<<j
                ban[j]|=1<<i
        nodes=[]
        @lru_cache(None)
        def go(S):
            active=list(bits(S))
            d=[dom[i] for i in active]
            if pair_budget(z,cap,d)<=bnd:
                tag,record='paired',[]
            elif dd:=witness(z,cap,bnd,d):
                tag,record='dual',list(dd)
            elif banmax:=max((ban[i]&S).bit_count() for i in active):
                i=min(i for i in active if (ban[i]&S).bit_count()==banmax)
                gone=go(S^(1<<i))
                present=go(S&~ban[i])
                tag,record='split',[i,gone,present,[(j,pair_w[i,j]) for j in bits(ban[i]&S)]]
            else:
                dc=None
                for W,B in WEIGHTS:
                    cost=basic_cost(z,cap,W,B)
                    if cost>bnd:continue
                    ds0=[(a,d0) for a,p in d if (d0:=deficit((a,p),W,B))>0]
                    if all(a in singleton for a,_ in ds0) and cost+sum(q for _,q in ds0)<=bnd:
                        dc=[W,B,[(i,deficit(dom[i],W,B),pair_w[i,i]) for i in active if deficit(dom[i],W,B)>0]]
                        break
                if dc:
                    tag,record='charged',dc
                else:
                    assert (row,delta)==(286,6)
                    assert forced_singleton_bound(g,z,cap,d)<=bnd
                    tag,record='forced',[]
            stats[tag]+=1
            nodes.append([S,tag,record])
            return len(nodes)-1
        root=go((1<<len(dom))-1)
        plans.append([row,delta,dom,root,nodes])
assert len(plans)==33
print(dict(stats))
print('max nodes',max(len(x[-1]) for x in plans))
Path(sys.argv[2]).write_text(json.dumps(plans,separators=(',',':'))+'\n')
