# Round 39: Gomory-fractional style CG cuts at the root using the HiGHS basis inverse bundled in scipy (scipy.optimize._highspy._core;
# no install). Cuts are emitted as CG multiplier dicts w (rows + 'u<j>' bound rows) and re-derived exactly by verify37.derive_cut.
import sys, math, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','r37'))
from verify37 import derive_cut
from scipy.optimize._highspy import _core as hc
def solve_basis(rows,nv,ub):
    h=hc._Highs(); h.setOptionValue('output_flag',False)
    lp=hc.HighsLp(); lp.num_col_=nv; lp.num_row_=len(rows)
    lp.col_cost_=np.zeros(nv); lp.col_lower_=np.zeros(nv); lp.col_upper_=np.array([float(u) if u is not None else np.inf for u in ub])
    INF=np.inf
    lp.row_lower_=np.array([float(r[2]) if r[2] is not None else -INF for r in rows]); lp.row_upper_=np.array([float(r[3]) for r in rows])
    # column-wise CSC
    cols=[[] for _ in range(nv)]
    for k,r in enumerate(rows):
        for j,v in r[1].items(): cols[j].append((k,float(v)))
    st=[0];ix=[];vl=[]
    for j in range(nv):
        for k,v in sorted(cols[j]): ix.append(k); vl.append(v)
        st.append(len(ix))
    lp.a_matrix_.format_=hc.MatrixFormat.kColwise; lp.a_matrix_.start_=np.array(st); lp.a_matrix_.index_=np.array(ix); lp.a_matrix_.value_=np.array(vl)
    lp.a_matrix_.num_col_=nv; lp.a_matrix_.num_row_=len(rows)
    h.passModel(lp); h.run()
    return h
def gomory_cuts(rows,nv,ub,maxc=100,obj=None):
    h=solve_basis(rows,nv,ub)
    if h.getModelStatus()!=hc.HighsModelStatus.kOptimal: return None,[]
    x=np.array(h.getSolution().col_value); bi=h.getBasicVariables()
    if isinstance(bi,tuple): bi=bi[1]
    m=len(rows); out=[]
    for r,b in enumerate(bi):
        if b<0: continue                       # basic row slack
        if abs(x[b]-round(x[b]))<1e-6: continue
        res=h.getBasisInverseRow(r)
        lam=np.array(res[1] if isinstance(res,tuple) else res)
        for sg in (1,-1):
            w={}
            for k in range(m):
                v=Fr(float(sg*lam[k])).limit_denominator(1000); f=v-math.floor(v)
                if rows[k][2] is not None and f>Fr(1,2): f=f-1        # equality row: nearest-integer residue (any sign)
                if f: w[str(k)]=str(f)
            c={}
            for k,s in w.items():
                for j,a in rows[int(k)][1].items(): c[j]=c.get(j,0)+Fr(s)*a
            for j,cj in c.items():
                f=cj-math.floor(cj)
                if f and ub[j] is not None and x[j]>=ub[j]-1e-9: w['u%d'%j]=str(1-f)
            cut=derive_cut(rows,w,list(ub))
            if cut is None or not cut[1]: continue
            viol=sum(float(v)*x[j] for j,v in cut[1].items())-cut[3]
            if viol>1e-4: out.append((viol,w,cut))
    out.sort(key=lambda t:-t[0]); return x,out[:maxc]
if __name__=="__main__":
    import json, os
    os.chdir('../r37'); from vmodel37 import model, anchor_reps
    D=json.load(open('profiles37.json')); p=D['ip'][int(sys.argv[1])]; reps,_=anchor_reps(p['cp2'])
    keys,rows,ub,cls=model(p,reps[0],sb=True); rows=list(rows); nv=len(keys)
    for rnd in range(int(sys.argv[2]) if len(sys.argv)>2 else 5):
        x,cs=gomory_cuts(rows,nv,ub)
        if x is None: print('root infeasible after',rnd,'rounds'); break
        print('round',rnd,'cuts',len(cs),'maxviol',cs[0][0] if cs else 0,flush=True)
        if not cs: break
        for v,w,c in cs: rows.append(c)
