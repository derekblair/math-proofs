# Cell (4,3) at Δ=10, e_out = e(Q) >= 12, e(Q) <= 17 (>=18 is Lemma K7C). native, Neon review pending.
# For each C-graph Q of the T=3 part and each F-class left bad by the SDR abstraction at e_out = e(Q), run typecp2.
import json, sys, itertools, networkx as nx, typecp2
from networkx.generators.atlas import graph_atlas_g
D=10; u=4
gs=graph_atlas_g()
cyc=[]
for L in range(3,u+1):
    for S in itertools.combinations(range(u),L):
        for p in itertools.permutations(S[1:]):
            if p[0]<p[-1]: cyc.append((S[0],)+p)
def okv(F,n):
    for c in cyc:
        L=len(c); es=[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L])) for i in range(L)]
        fe=[e for e in es if e in F]
        if L+len(fe)!=8: continue
        r=sorted(max(0,min(n[a],n[b])-2) for a,b in fe)
        if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
def badF(eout):
    res=[]
    for g in gs:
        if g.number_of_nodes()!=u: continue
        F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in range(u)]
        cap=[min(D,D-(u-1)+dF[x]) for x in range(u)]
        need=7*(D-3)+1-(u*(u-1)//2-len(F))-eout
        if sum(cap)<need: continue
        found=[False]
        def rec(i,rem,cur):
            if found[0]: return
            if i==u:
                if rem==0 and not okv(F,cur): found[0]=True
                return
            lo=max(0,rem-sum(cap[i+1:])); hi=min(cap[i],rem)
            for v in range(lo,hi+1): rec(i+1,rem-v,cur+[v])
        rec(0,max(need,0),[])
        if found[0]: res.append(sorted(F))
    return res
Qs=[]
for g in gs:
    n=g.number_of_nodes(); e=g.number_of_edges()
    if n in (6,7) and 12<=e<=17 and nx.is_connected(g): Qs.append((f'C{n}_{e}_{len(Qs)}',n,[tuple(sorted(x)) for x in g.edges()]))
K5=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
Qs.append(('K5+K3',8,K5+[(5,6),(5,7),(6,7)])); Qs.append(('K5+P3',8,K5+[(5,6),(6,7)]))
Qs.append(('K5-e+K3',8,K5[1:]+[(5,6),(5,7),(6,7)]))
lo,hi=int(sys.argv[1]),int(sys.argv[2])
done=set()
try:
    for l in open('cells43.jsonl'): r=json.loads(l); done.add((r['Q'],json.dumps(r['F'])))
except FileNotFoundError: pass
import subprocess
def job(u,F,q,CQ,mc,tl):
    sp=json.dumps({'u':u,'F':[list(x) for x in F],'q':q,'CQ':[list(x) for x in CQ],'maxconn':mc,'timeout':tl})
    p=subprocess.run(['prlimit','--as=5000000000','../venv/bin/python','one_job.py',sp],capture_output=True,text=True)
    try: return json.loads(p.stdout.strip().splitlines()[-1])
    except Exception: return {'status':'JOBFAIL rc=%d'%p.returncode,'time':None}
out=open('cells43.jsonl','a'); cache={}
import os
OPEN=None
if os.path.exists('qfilter43b.json'):
    OPEN={(n,json.dumps(F)) for n,F in json.load(open('qfilter43b.json'))['open']}
print(len(Qs),'Q graphs',flush=True)
for name,q,cq in Qs[lo:hi]:
    e=len(cq)
    if e not in cache: cache[e]=badF(e)
    for F in cache[e]:
        if (name,json.dumps([list(x) for x in F])) in done: continue
        if OPEN is not None and (name,json.dumps([list(x) for x in F])) not in OPEN: continue
        CQ=[(a+u,b+u) for a,b in cq]
        r=job(u,F,q,CQ,1,300)
        if r['status']!='INFEASIBLE': r=job(u,F,q,CQ,2,900)
        rec={'Q':name,'CQ':cq,'F':F,'status':r['status'],'time':r.get('time')}
        if 'types' in r: rec['sol']={k:r[k] for k in ('coreC','coreG','types')}
        out.write(json.dumps(rec)+'\n'); out.flush(); print(name,F,r['status'],r.get('time'),flush=True)
