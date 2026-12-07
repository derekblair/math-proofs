# Round 33: gen32 with exact enumeration pricing and top-k columns per branch. Same model and soundness as gen32.py.
# Pricing: enumerate every 5-multiset of geometries g = (type, S, f) containing branch j (computed once in branch-0 coordinates
# and mapped by the transposition sigma_j). For a fixed multiset F is determined, and each member independently takes its best
# D-variant among the valid ones (F_i + D_i >= m - 1 for every i not in S). This is exact: it maximises over all valid patterns.
import itertools, numpy as np, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack
import gen32
B=range(6)
def sig(j,x): return j if x==0 else (0 if x==j else x)
class Pricer:
    def __init__(s,types,C,maxms=40_000_000):
        s.C=C
        s.geo=[]; seen=set()
        for c in C:
            g=(c['ti'],c['S'],tuple(c['f'][i] for i in c['S']))
            if 0 in c['S'] and g not in seen: seen.add(g); s.geo.append((g,c['m']))
        s.idx={}
        for ci,c in enumerate(C): s.idx.setdefault((c['ti'],c['S'],tuple(c['f'][i] for i in c['S'])),[]).append(ci)
        G=len(s.geo); s.G=G
        from math import comb
        s.nms=comb(G+4,5); assert s.nms<=maxms,(G,s.nms)
        s.M=np.fromiter(itertools.chain.from_iterable(itertools.combinations_with_replacement(range(G),5)),dtype=np.int16,count=5*s.nms).reshape(-1,5)
        fv=np.zeros((G,6),np.int8)
        for g,((ti,S,f),m) in enumerate(s.geo):
            for i,v in zip(S,f): fv[g,i]=v
        F=fv[s.M[:,0]].astype(np.int8)
        for k in range(1,5): F+=fv[s.M[:,k]]
        s.mg=np.array([m for _,m in s.geo]); s.miss=[[i for i in B if i not in S] for (ti,S,f),m in s.geo]
        pw=np.zeros((G,6),np.int32)
        for g in range(G):
            for r,i in enumerate(s.miss[g]): pw[g,i]=max(1,s.mg[g])**r
        cap=np.maximum(s.mg-1,0)
        s.codes=np.zeros((s.nms,5),np.int32)
        for k in range(5):
            g=s.M[:,k]; cg=cap[g][:,None]
            s.codes[:,k]=(pw[g]*np.minimum(F,cg)).sum(1)
        del F
        s.size=[max(1,s.mg[g])**len(s.miss[g]) for g in range(G)]; s.off=np.concatenate([[0],np.cumsum(s.size)[:-1]]).astype(np.int64)
        for k in range(5): s.codes[:,k]+=s.off[s.M[:,k]]
    def tables(s,j,lamL):
        T=np.full(sum(s.size),-np.inf); A=np.full(sum(s.size),-1,np.int64)
        for g,((ti,S,f),m) in enumerate(s.geo):
            Sj=tuple(sorted(sig(j,x) for x in S)); fj=dict((sig(j,x),v) for x,v in zip(S,f)); key=(ti,Sj,tuple(fj[i] for i in Sj))
            cl=s.idx.get(key,[]); base=max(1,m); miss=s.miss[g]
            for code in range(s.size[g]):
                capF=[];cc=code
                for _ in miss: capF.append(cc%base); cc//=base
                best=-np.inf;arg=-1
                for ci in cl:
                    D=s.C[ci]['D']
                    if all(capF[r]+D.get(sig(j,i),0)>=m-1 for r,i in enumerate(miss)):
                        v=lamL.get(ci,0.0)
                        if v>best: best=v;arg=ci
                T[s.off[g]+code]=best; A[s.off[g]+code]=arg
        return T,A
    def price(s,j,lamL,lamQ,topk=200,chunk=4_000_000):
        T,A=s.tables(j,lamL); best=[];vals=[]
        for a in range(0,s.nms,chunk):
            cd=s.codes[a:a+chunk]; sc=T[cd].sum(1)+lamQ
            ok=np.isfinite(sc)
            if not ok.any(): continue
            sc[~ok]=-np.inf
            kk=min(topk,len(sc)); top=np.argpartition(-sc,kk-1)[:kk]
            for t in top:
                if sc[t]>1e-7: best.append(a+t); vals.append(sc[t])
        order=np.argsort(-np.array(vals))[:topk] if vals else []
        pats=[tuple(sorted(int(A[x]) for x in s.codes[best[o]])) for o in order]
        mx=max(vals) if vals else -np.inf
        return -mx,pats
def lp(p,maxit=300,verbose=False,topk=200,extra_rows=None):
    types,C,rows,rhs,kind,META=gen32.build(p)
    if extra_rows: extra_rows(types,C,rows,rhs,kind,META)
    nc=len(C); nr=len(rows); t0=time.time(); PR=Pricer(types,C)
    if verbose: print('  classes',nc,'geometries',PR.G,'multisets',PR.nms,'%.0fs'%(time.time()-t0),flush=True)
    eq=[r for r in range(nr) if kind[r]=='eq']; ub=[r for r in range(nr) if kind[r]=='ub']
    ep={r:t for t,r in enumerate(eq)}
    def mat(rs):
        d=[];ri=[];ci=[]
        for t,r in enumerate(rs):
            for c,v in rows[r].items(): d.append(v); ri.append(t); ci.append(c)
        return csr_matrix((d,(ri,ci)),shape=(len(rs),nc))
    Aeq0=mat(eq); Aub0=mat(ub); ne=len(eq); nu=len(ub)
    beq=np.array([rhs[r] for r in eq],float); bub=np.array([rhs[r] for r in ub],float)
    cols=[]; colset=set(); res=None
    for it in range(maxit):
        ri=[];ci=[]
        for t,(j,pat) in enumerate(cols):
            for c in pat: ri.append(ep[META[('L',j,c)]]); ci.append(t)
            ri.append(ep[META[('Q',j)]]); ci.append(t)
        E=csr_matrix((np.ones(len(ri)),(ri,ci)),shape=(ne,len(cols)))
        Aeq=hstack([Aeq0,csr_matrix(np.eye(ne)),-csr_matrix(np.eye(ne)),E]).tocsr()
        Aub=hstack([Aub0,csr_matrix((nu,2*ne+len(cols)))]).tocsr()
        cost=np.concatenate([np.zeros(nc),np.ones(2*ne),np.zeros(len(cols))])
        res=linprog(cost,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*(nc+2*ne)+[(0,25)]*len(cols),method='highs')
        if res.status!=0: return 'lperr',it,None
        lam=res.eqlin.marginals; new=[]; minrc=0
        for j in B:
            lamL={c:lam[ep[META[('L',j,c)]]] for c in range(nc) if ('L',j,c) in META}
            rc,pats=PR.price(j,lamL,lam[ep[META[('Q',j)]]],topk)
            minrc=min(minrc,rc)
            for pat in pats:
                if (j,pat) not in colset: new.append((j,pat)); colset.add((j,pat))
        if verbose: print('  it',it,'phase1 %.6f'%res.fun,'cols',len(cols),'new',len(new),'minrc %.3g'%minrc,'%.0fs'%(time.time()-t0),flush=True)
        if res.fun<1e-7: return 'feasible',it,res
        if not new: return 'infeasible',it,(res,cols,C,META,eq,ub)
        cols+=new
    return 'maxit',maxit,None
if __name__=='__main__':
    import pickle; sys.path.insert(0,'../r21')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
    if '-233' in sys.argv: sel=[p for p in sel if any(t[:3]==(2,3,3) for t,c in p['types'])]
    idx=[int(x) for x in sys.argv[1:] if x[0]!='-'] or range(len(sel))
    for n in idx:
        p=sel[n]; t=time.time()
        try: st,it,_=lp(p,verbose='-v' in sys.argv)
        except AssertionError as e: st,it='too-big',str(e)
        print(n,st,it,'%.0fs'%(time.time()-t),p['n222'],p['types'],flush=True)
