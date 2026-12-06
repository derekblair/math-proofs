# DFS branch-and-bound feasibility tree on the big-M LP relaxation (leaf = LP infeasible). Measures tree size. native.
import sys, json, time, numpy as np
from scipy.optimize import linprog
import relaxlp
p=relaxlp.load(sys.argv[1]); cap=int(sys.argv[2]); BOOLONLY=len(sys.argv)>3
A,b,bnd0=relaxlp.build(p)
n=A.shape[1]; isbool=[bnd0[i]==(0,1) for i in range(n)]
leaves=0; nodes=0; t0=time.time(); maxd=0
def solve(bnd):
    return linprog(np.zeros(n),A_ub=A,b_ub=b,bounds=bnd,method='highs')
def rec(bnd,depth):
    global leaves,nodes,maxd
    nodes+=1; maxd=max(maxd,depth)
    if nodes>cap: raise TimeoutError
    r=solve(bnd)
    if r.status==2: leaves+=1; return
    if r.status!=0: raise RuntimeError(r.status)
    x=r.x; frac=[(abs(x[i]-round(x[i])),i) for i in range(n) if isbool[i] and bnd[i][0]<bnd[i][1] and abs(x[i]-round(x[i]))>1e-6]
    if not frac and BOOLONLY: raise SystemExit(f"BOOLS INTEGRAL, LP feasible at depth {depth} after {nodes} nodes")
    if not frac: frac=[(abs(x[i]-round(x[i])),i) for i in range(n) if bnd[i][0]<bnd[i][1] and abs(x[i]-round(x[i]))>1e-6]
    if not frac: raise SystemExit(f'INTEGER FEASIBLE at depth {depth}: relaxation is not closed by LP B&B (model feasible?)')
    _,i=max(frac); v=x[i]; lo,hi=bnd[i]
    for nb in ((lo,int(np.floor(v))),(int(np.floor(v))+1,hi)):
        bb=list(bnd); bb[i]=nb; rec(bb,depth+1)
try:
    rec(list(bnd0),0); print(json.dumps({'status':'CLOSED','nodes':nodes,'leaves':leaves,'maxdepth':maxd,'time':round(time.time()-t0,1)}))
except TimeoutError:
    print(json.dumps({'status':'CAP','nodes':nodes,'leaves':leaves,'maxdepth':maxd,'time':round(time.time()-t0,1)}))
