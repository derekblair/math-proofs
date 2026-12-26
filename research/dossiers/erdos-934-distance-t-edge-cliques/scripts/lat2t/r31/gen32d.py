# Round 33: gen32d = gen32c plus the one-unit-per-A_r rule as pattern validity. Sound (girth 6):
# Let P = N(y) ∩ N4 (5 vertices). A non-clean N4-neighbour x' of some x in P is not in P (that would make a triangle x'-x-y),
# and it is adjacent to at most one member of P (two would make the 4-cycle x'-x1-y-x2). Also |D(x)| := sum_{i not in S(x)} D_i(x)
# <= Dmax * (number of non-clean N4-neighbours of x), with Dmax = max over non-clean types of the largest delta-sum Delta = w - k. So
#   (AR) sum_{x in P} ceil(|D(x)| / Dmax) <= N_W - #(non-clean members of P),  where N_W = total number of non-clean N4 vertices.
# Pricing stays exact: each member chooses a D-variant, and a knapsack DP over the levels l = ceil(|D|/Dmax) runs with
# budget N_W - nnc(P).
import sys, time, pickle, itertools, math, numpy as np
import gen32b, gen32c
B=range(6); sig=gen32b.sig
class PricerAR(gen32b.Pricer):
    def setup_ar(s,types):
        nonc=[(t,c) for t,c in types if c and t[0]!=t[2]]
        s.NW=sum(c for t,c in nonc); s.Dm=max([t[2]-t[0] for t,c in nonc]+[1])
        isnc=np.array([1 if s.geo[g][0][0] in [ti for ti,(t,c) in enumerate(types) if c and t[0]!=t[2]] else 0 for g in range(s.G)])
        s.bud=(s.NW-isnc[s.M].sum(1)).astype(np.int16)
        s.L=s.NW
    def tables_lev(s,j,lamL):
        L=s.L; T=np.full((sum(s.size),L+1),-np.inf); A=np.full((sum(s.size),L+1),-1,np.int64)
        for g,((ti,S,f),m) in enumerate(s.geo):
            Sj=tuple(sorted(sig(j,x) for x in S)); fj=dict((sig(j,x),v) for x,v in zip(S,f)); key=(ti,Sj,tuple(fj[i] for i in Sj))
            cl=s.idx.get(key,[]); base=max(1,m); miss=s.miss[g]
            for code in range(s.size[g]):
                capF=[];cc=code
                for _ in miss: capF.append(cc%base); cc//=base
                for ci in cl:
                    D=s.C[ci]['D']
                    if all(capF[r]+D.get(sig(j,i),0)>=m-1 for r,i in enumerate(miss)):
                        lev=math.ceil(sum(D.values())/s.Dm)
                        if lev>L: continue
                        v=lamL.get(ci,0.0); row=s.off[g]+code
                        if v>T[row,lev]: T[row,lev]=v; A[row,lev]=ci
        return T,A
    def price(s,j,lamL,lamQ,topk=200,chunk=1_000_000):
        T,A=s.tables_lev(j,lamL); L=s.L; best=[];vals=[]
        for a in range(0,s.nms,chunk):
            cd=s.codes[a:a+chunk]; n=len(cd); bud=s.bud[a:a+chunk]
            cur=np.full((n,L+1),-np.inf); cur[:,0]=0
            for k in range(5):
                Tk=T[cd[:,k]]; new=np.full((n,L+1),-np.inf)
                for l in range(L+1):
                    if not np.isfinite(Tk[:,l]).any(): continue
                    new[:,l:]=np.maximum(new[:,l:],cur[:,:L+1-l]+Tk[:,l:l+1])
                cur=new
            # best within budget: max over b <= bud
            cm=np.maximum.accumulate(cur,axis=1)
            bb=np.clip(bud,-1,L); sc=np.where(bb>=0,cm[np.arange(n),np.maximum(bb,0)],-np.inf)+lamQ
            kk=min(topk,n); top=np.argpartition(-sc,kk-1)[:kk]
            for t in top:
                if sc[t]>1e-7: best.append(a+t); vals.append(sc[t])
        order=np.argsort(-np.array(vals))[:topk] if vals else []
        pats=[]
        for o in order:
            t=best[o]; rowsk=s.codes[t]; b=int(s.bud[t])
            # small exact DP with backtracking
            opts=[[(l,T[r,l],A[r,l]) for l in range(L+1) if np.isfinite(T[r,l])] for r in rowsk]
            bestv=-np.inf;bestc=None
            for comb in itertools.product(*opts):
                if sum(x[0] for x in comb)<=b:
                    v=sum(x[1] for x in comb)
                    if v>bestv: bestv=v;bestc=comb
            pats.append(tuple(sorted(int(x[2]) for x in bestc)))
        mx=max(vals) if vals else -np.inf
        return -mx,pats
_orig=gen32b.Pricer
def mk(types,C):
    pr=PricerAR(types,C); pr.setup_ar(types); return pr
if __name__=='__main__':
    sys.path.insert(0,'../r21')
    from g6_enum import key
    gen32b.Pricer=mk
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
    if '-233' in sys.argv: sel=[p for p in sel if any(t[:3]==(2,3,3) for t,c in p['types'])]
    idx=[int(x) for x in sys.argv[1:] if x[0]!='-'] or range(len(sel))
    for n in idx:
        p=sel[n]; t=time.time()
        try: st,it,_=gen32b.lp(p,verbose='-v' in sys.argv,extra_rows=gen32c.ps_rows)
        except AssertionError as e: st,it='too-big',str(e)
        print(n,st,it,'%.0fs'%(time.time()-t),p['n222'],p['types'],flush=True)
