# Cell (3,4) at Δ=10 residue (native, Neon review pending): Q = 9-vertex C-graph with >= 20 edges and no 7-set with
# >= 18 edges (geng list dense/q_d7_9_20.g6, 71 graphs), or Q = (K7 - 4 edges) + K3; F with e(G[U]) <= e(Q) - 20.
import json, itertools, networkx as nx, typecp2
gs=[nx.from_graph6_bytes(l.strip().encode()) for l in open('dense/q_d7_9_20.g6')]
Qs=[(f'Q9_{i}_{g.number_of_edges()}',9,[tuple(sorted(e)) for e in g.edges()]) for i,g in enumerate(gs)]
K7=list(itertools.combinations(range(7),2)); seen=[]
for M in itertools.combinations(K7,4):
    g=nx.Graph(); g.add_nodes_from(range(7)); g.add_edges_from(set(K7)-set(M))
    if not nx.is_connected(g) or any(nx.is_isomorphic(g,h) for h in seen): continue
    seen.append(g); Qs.append((f'K7-4_{len(seen)}+K3',10,sorted(g.edges())+[(7,8),(7,9),(8,9)]))
Fall=[[],[(0,1)],[(0,1),(0,2)],[(0,1),(0,2),(1,2)]]
done=set()
try:
    for l in open('cells34.jsonl'): r=json.loads(l); done.add((r['Q'],json.dumps(r['F'])))
except FileNotFoundError: pass
import subprocess
def job(u,F,q,CQ,mc,tl):
    sp=json.dumps({'u':u,'F':[list(x) for x in F],'q':q,'CQ':[list(x) for x in CQ],'maxconn':mc,'timeout':tl})
    p=subprocess.run(['prlimit','--as=5000000000','../venv/bin/python','one_job.py',sp],capture_output=True,text=True)
    try: return json.loads(p.stdout.strip().splitlines()[-1])
    except Exception: return {'status':'JOBFAIL rc=%d'%p.returncode,'time':None}
out=open('cells34.jsonl','a')
print(len(Qs),flush=True)
for name,q,cq in Qs:
    for F in Fall:
        if 3-len(F) > len(cq)-20: continue
        if (name,json.dumps([list(x) for x in F])) in done: continue
        CQ=[(a+3,b+3) for a,b in cq]
        r=job(3,F,q,CQ,1,300)
        if r['status']!='INFEASIBLE': r=job(3,F,q,CQ,2,900)
        rec={'Q':name,'CQ':cq,'F':F,'status':r['status'],'time':r.get('time')}
        if 'types' in r: rec['sol']={k:r[k] for k in ('coreC','coreG','types')}
        out.write(json.dumps(rec)+'\n'); out.flush(); print(name,F,r['status'],r.get('time'),flush=True)
