# Round 29: an independent solver check of the per-root IP kills. Each zrun/zrunB "killed" profile is re-solved with
# OR-Tools CP-SAT, which uses exact integer arithmetic, on the same gen27 z-model, with every anchor configuration up to S6,
# with the V2 placement as binary variables.
# Coefficients are asserted to be integers. Variable upper bounds: the model's finite bounds; otherwise 2000, which the
# equality rows imply. Status INFEASIBLE from CP-SAT is a proof of infeasibility under exact arithmetic.
# Output: /var/tmp/e934/r29_cpsat.pkl = {key: status}.
import pickle,sys,itertools,signal,os,numpy as np
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27')
from multiprocessing import Pool
from g6_enum import key
import gen27
from ortools.sat.python import cp_model
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
L={key(p):p for p in P if key(p) in keep}
TL=float(sys.argv[2]) if __name__=="__main__" else 120.0
def ancs(p):
    perms=list(itertools.permutations(range(6))); seen=set(); out=[]
    for anc in itertools.product(gen27.Q,repeat=p['cp2']):
        cf=min(tuple(sorted(tuple(sorted((pm[x],pm[y]))) for x,y in anc)) for pm in perms)
        if cf not in seen: seen.add(cf); out.append(cf)
    return out
def solve(p,anc):
    var,A,lo,hi,ub=gen27.build(p,None,anc)
    assert np.all(A==np.round(A))
    m=cp_model.CpModel(); n=len(var)
    X=[m.NewIntVar(0,int(ub[j]) if np.isfinite(ub[j]) else 2000,f"x{j}") for j in range(n)]
    for r in range(A.shape[0]):
        nz=np.nonzero(A[r])[0]; expr=sum(int(A[r][j])*X[j] for j in nz)
        if np.isfinite(lo[r]) and np.isfinite(hi[r]) and lo[r]==hi[r]: m.Add(expr==int(lo[r]))
        else:
            if np.isfinite(lo[r]): assert lo[r]==round(lo[r]); m.Add(expr>=int(lo[r]))
            if np.isfinite(hi[r]): assert hi[r]==round(hi[r]); m.Add(expr<=int(hi[r]))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=TL; s.parameters.num_workers=2
    st=s.Solve(m)
    return {cp_model.INFEASIBLE:'infeasible',cp_model.FEASIBLE:'feasible',cp_model.OPTIMAL:'feasible'}.get(st,'unknown')
def job(k):
    p=L[k]; worst='infeasible'
    for anc in ancs(p):
        st=solve(p,anc)
        if st=='feasible': return k,'FEASIBLE'
        if st=='unknown': worst='unknown'
    return k,worst
if __name__=="__main__":
    from collections import Counter
    killed=[]
    for f in ['/var/tmp/e934/r27_zrun.pkl','/var/tmp/e934/r27_zrunB.pkl']:
        killed+=[k for k,st in pickle.load(open(f,'rb')) if st=='killed']
    done={}
    if os.path.exists('/var/tmp/e934/r29_cpsat.pkl'): done=pickle.load(open('/var/tmp/e934/r29_cpsat.pkl','rb'))
    todo=[k for k in dict.fromkeys(killed) if k not in done]
    print("to check",len(todo),"already",len(done),flush=True)
    c=Counter(done.values())
    with Pool(int(sys.argv[1])) as pool:
        for n,(k,st) in enumerate(pool.imap_unordered(job,todo)):
            done[k]=st; c[st]+=1
            if st!='infeasible': print("  ",st,L[k]['cp2'],L[k]['e'],L[k]['n222'],L[k]['types'],flush=True)
            if n%10==0: print(n,dict(c),flush=True); pickle.dump(done,open('/var/tmp/e934/r29_cpsat.pkl','wb'))
    pickle.dump(done,open('/var/tmp/e934/r29_cpsat.pkl','wb')); print("FINAL",dict(c),flush=True)
