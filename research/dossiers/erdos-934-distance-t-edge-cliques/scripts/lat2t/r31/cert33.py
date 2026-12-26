# Round 33: exact Farkas certificates for gen32d kills (gen32 model + PS rows + AR pattern validity).
# Farkas: for feasible x, h.x >= lam.b + mu.c with h = Aeq^T lam + Aub^T mu (mu <= 0). Box: n_c in [0, type count], q in [0, 25].
# Take the HiGHS duals and round them to 1/Dd. Compute h exactly for every n column. For the pattern columns of branch j compute
# exactly (integer DP, same exact enumeration as the pricing) delta_j = max over ALL AR-valid patterns of h. Then lower lam_Q(j)
# by delta_j^+, which makes every pattern h <= 0 and costs 25 delta_j^+ in val.
# Certified if val = lam.b + mu.c - sum_{n: h>0} h*cnt - 25 sum_j delta_j^+ > 0.
import sys, time, pickle, json, itertools, math, numpy as np
from fractions import Fraction as Fr
import gen32, gen32b, gen32c, gen32d
B=range(6); sig=gen32b.sig
def exact_max(PR,j,LLint,lQint):
    # integer version of PricerAR.price: max over AR-valid patterns of sum LL + lQ (all scaled by Dd)
    L=PR.L; NEG=-(1<<60)
    T=np.full((sum(PR.size),L+1),NEG,dtype=np.int64)
    for g,((ti,S,f),m) in enumerate(PR.geo):
        Sj=tuple(sorted(sig(j,x) for x in S)); fj=dict((sig(j,x),v) for x,v in zip(S,f)); key=(ti,Sj,tuple(fj[i] for i in Sj))
        cl=PR.idx.get(key,[]); base=max(1,m); miss=PR.miss[g]
        for code in range(PR.size[g]):
            capF=[];cc=code
            for _ in miss: capF.append(cc%base); cc//=base
            for ci in cl:
                D=PR.C[ci]['D']
                if all(capF[r]+D.get(sig(j,i),0)>=m-1 for r,i in enumerate(miss)):
                    lev=math.ceil(sum(D.values())/PR.Dm)
                    if lev<=L:
                        row=PR.off[g]+code; T[row,lev]=max(T[row,lev],LLint.get(ci,0))
    best=NEG
    for a in range(0,PR.nms,1_000_000):
        cd=PR.codes[a:a+1_000_000]; n=len(cd); bud=PR.bud[a:a+1_000_000].astype(np.int64)
        cur=np.full((n,L+1),NEG,dtype=np.int64); cur[:,0]=0
        for k in range(5):
            Tk=T[cd[:,k]]; new=np.full((n,L+1),NEG,dtype=np.int64)
            for l in range(L+1):
                cand=cur[:,:L+1-l]+Tk[:,l:l+1]
                cand[(cur[:,:L+1-l]<=NEG//2)|(Tk[:,l:l+1]<=NEG//2)]=NEG
                new[:,l:]=np.maximum(new[:,l:],cand)
            cur=new
        cm=np.maximum.accumulate(cur,axis=1)
        ok=bud>=0; v=cm[np.arange(n),np.clip(bud,0,L)]; v=v[ok]
        if len(v): best=max(best,int(v.max()))
    return best+lQint
def certify(p,dens=(60,720,5040,10**6)):
    gen32b.Pricer=gen32d.mk
    st,it,out=gen32b.lp(p,extra_rows=gen32c.ps_rows)
    if st!='infeasible': return st,None
    res=out[0]
    types,C,rows,rhs,kind,META=gen32.build(p); gen32c.ps_rows(types,C,rows,rhs,kind,META)
    eq=[r for r in range(len(rows)) if kind[r]=='eq']; ub=[r for r in range(len(rows)) if kind[r]=='ub']
    PR=gen32d.mk(types,C); cnt={ti:c for ti,(t,c) in enumerate(types)}
    for Dd in dens:
        lam={r:Fr(round(x*Dd),Dd) for r,x in zip(eq,res.eqlin.marginals)}
        mu={r:min(Fr(0),Fr(round(x*Dd),Dd)) for r,x in zip(ub,res.ineqlin.marginals)}
        y={**lam,**mu}
        h=[Fr(0)]*len(C)
        for r,v in y.items():
            if v:
                for c,a in rows[r].items(): h[c]+=v*Fr(a)
        val=sum((y[r]*Fr(rhs[r]) for r in y),Fr(0))
        for c in range(len(C)):
            if h[c]>0: val-=h[c]*cnt[C[c]['ti']]
        deltas=[]
        for j in B:
            LL={c:int(lam[META[('L',j,c)]]*Dd) for c in range(len(C)) if ('L',j,c) in META}
            mx=exact_max(PR,j,LL,int(lam[META[('Q',j)]]*Dd))
            d=Fr(max(0,mx),Dd); deltas.append(d); val-=25*d
        if val>0: return 'certified',{'Dd':Dd,'val':str(val),'deltas':[str(d) for d in deltas],'lam':{str(r):str(v) for r,v in lam.items()},'mu':{str(r):str(v) for r,v in mu.items() if v}}
    return 'cert-failed',None
if __name__=='__main__':
    sys.path.insert(0,'../r21')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
    sel=[p for p in sel if any(t[:3]==(2,3,3) for t,c in p['types'])]
    import os; os.makedirs('certs33',exist_ok=True)
    for n in [int(x) for x in sys.argv[1:]]:
        t=time.time(); st,c=certify(sel[n]); print(n,st,c and c['Dd'],c and float(Fr(c['val'])),'%.0fs'%(time.time()-t),flush=True)
        if c: json.dump({'profile':str(key(sel[n])),**c},open('certs33/g32d_233_%02d.json'%n,'w'))
