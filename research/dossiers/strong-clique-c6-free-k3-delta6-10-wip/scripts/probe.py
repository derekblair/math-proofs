import sys, time, json
sys.dont_write_bytecode=True
sys.path.insert(0,'/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver
n,r0,D,T=map(int,sys.argv[1:5])
t0=time.time(); base,nv=cg.cnf_gen(n,r0,D,T); cuts=0; it=0
with Solver(name="cadical195",bootstrap_with=base) as s:
    while True:
        it+=1
        if not s.solve(): st="UNSAT"; break
        adj,edges,cl=cg.decode_graph(n,s.get_model())
        cy=cg.find_c6_cycles(adj,n,limit=50)
        if not cy: st="SAT"; break
        for c in cy: s.add_clause(cg.c6_clause(n,c)); cuts+=1
print(json.dumps(dict(n=n,r0=r0,D=D,T=T,vars=nv,clauses=len(base),status=st,iters=it,cuts=cuts,s=round(time.time()-t0,2))),flush=True)
