import itertools, collections, sys
from abs import graphs_on, orbits
from ext import closed_ext
u=5
def lemQ(G,n,thr=3):
    for y in range(u):
        nb=[v for v in G[y]]
        for x,z in itertools.combinations(nb,2):
            if n[x]>=thr and n[z]>=thr: return True
    return False
def vecs(cap,need):
    out=[]
    def rec(i,left,cur):
        if i==u-1:
            if 0<=left<=cap[i]: out.append(tuple(cur+[left]))
            return
        rest=sum(cap[i+1:])
        for x in range(max(0,left-rest),min(cap[i],left)+1): rec(i+1,left-x,cur+[x])
    rec(0,need,[])
    return out
for eo in (8,9,10):
    tot=0; byLQ=0; byExt=0; resid=[]
    for G in graphs_on(u):
        e=G.number_of_edges(); need=50-e-eo
        cap=[10-G.degree(v) for v in range(u)]
        if need>sum(cap): continue
        for n in vecs(cap,need):
            tot+=1
            if lemQ(G,n): byLQ+=1
            elif closed_ext(n,cap,G,u): byExt+=1
            else: resid.append((tuple(sorted(G.edges())),n))
    print("e_out",eo,"vectors",tot,"LemmaQ",byLQ,"ext/abs only",byExt,"RESIDUAL",len(resid))
    for r in resid[:20]: print("   ",r)
