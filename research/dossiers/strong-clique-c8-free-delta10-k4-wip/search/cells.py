# driver: run typecp2 over all F classes for cell (u, Q-variant); native, Neon review pending
import sys, json, itertools, time, typecp2
from networkx.generators.atlas import graph_atlas_g
u=int(sys.argv[1]); qname=sys.argv[2]; tl=int(sys.argv[3]); D=10; tgt=50
QV={'none':(0,[]),'K2':(2,[(0,1)]),'P3':(3,[(0,1),(1,2)]),'K3':(3,[(0,1),(0,2),(1,2)])}
q,cq=QV[qname]; CQ=[(a+u,b+u) for a,b in cq]
gs=[g for g in graph_atlas_g() if g.number_of_nodes()==u]
out=open(f'cells_{u}_{qname}.jsonl','a')
for i,g in enumerate(gs):
    F=[tuple(sorted(e)) for e in g.edges()]
    eGU=u*(u-1)//2-len(F)
    if D*u-eGU+len(CQ)<tgt: continue
    r=typecp2.run(u,F,q=q,CQ=CQ,D=D,target=tgt,timeout=tl,workers=6)
    rec={'u':u,'Q':qname,'i':i,'F':F,'status':r['status'],'time':r.get('time')}
    if 'types' in r: rec['sol']={k:r[k] for k in ('coreC','coreG','types')}
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(i,len(F),r['status'],r.get('time'),flush=True)
