# Profile a_d>0 pair classes of DT graphs: same-level correction, block degree distributions,
# equitable-refinement cells (on T = N(x) ∪ N(y), distance-coloured) per layer.
import sys, numpy as np
from collections import Counter
sys.path.insert(0,'/workspace/research/WIDE/q92')
from fasttame import spheres, bits, sph, grape_graph, tame_at

def load(f):
    if f.endswith('.g'):
        adj,n,_=grape_graph(f); return adj,n
    rows=[l.strip() for l in open(f) if l.strip()]; n=len(rows)
    if any(len(r)!=n or set(r)-set('01') for r in rows): raise ValueError('BADFORMAT')
    adj=[int(r[::-1],2) for r in rows]; return adj,n

def refine(T, Dm, init):
    col=list(init)
    while True:
        k=len(set(col))
        sig=[]
        for i in range(len(T)):
            c=Counter(zip(col, Dm[i])); sig.append((col[i],tuple(sorted(c.items()))))
        m={s:j for j,s in enumerate(sorted(set(sig)))}
        col=[m[s] for s in sig]
        if len(set(col))==k: return col

def prof(f, maxT=1400):
    adj,n=load(f); name=f.split('/')[-1]
    cache={}
    def S(u):
        if u not in cache: cache[u]=spheres(adj,u,n)
        return cache[u]
    x=0; Sx_=S(x); out=[]
    for D in range(1,len(Sx_)):
        y=(Sx_[D]&-Sx_[D]).bit_length()-1; Sy_=S(y)
        Nx,Ny=adj[x],adj[y]
        Sx=Nx&sph(Sy_,D); Px=Nx&sph(Sy_,D+1); Sy=Ny&sph(Sx_,D); Py=Ny&sph(Sx_,D+1)
        aD=Sy.bit_count()
        if aD==0: continue
        corr=Counter(( sph(S(u),D)&Sy).bit_count() for u in bits(Px))
        dm1=Counter((sph(S(u),D-1)&Sy).bit_count() for u in bits(Sx))
        d0=Counter((sph(S(u),D)&Py).bit_count() for u in bits(Px))
        d0r=Counter((sph(S(w),D)&Px).bit_count() for w in bits(Py))
        # mixed: star->plus at distance D
        ok,why=tame_at(adj,n,x,y,{})
        rec=dict(g=name,n=n,k=adj[0].bit_count(),D=D,aD=aD,bD=Px.bit_count(),corr=dict(corr),
                 Bm1=dict(dm1),B0=dict(d0),B0r=dict(d0r),tame=ok)
        T=sorted(set(bits(Nx|Ny)))
        if len(T)<=maxT:
            idx={v:i for i,v in enumerate(T)}
            Dm=[[0]*len(T) for _ in T]
            for i,v in enumerate(T):
                sv=S(v)
                for j,m in enumerate(sv):
                    mm=m
                    for w in bits(mm & (Nx|Ny)): Dm[i][idx[w]]=j
            init=[(Dm[i][idx[x]] if x in idx else 9, Dm[i][idx[y]] if y in idx else 9) for i in range(len(T))]
            # x,y are not in T generally; use spheres
            init=[(next(j for j,m in enumerate(S(v)) if m>>x&1), next(j for j,m in enumerate(S(v)) if m>>y&1)) for v in T]
            col=refine(T,Dm,init)
            def cells(mask): return len({col[idx[v]] for v in bits(mask)})
            rec.update(cells=dict(Sx=cells(Sx),Sy=cells(Sy),Px=cells(Px),Py=cells(Py)))
        out.append(rec); print(rec, flush=True)
        if len(cache)>2500: cache.clear()
    return out

if __name__=='__main__':
    for f in sys.argv[1:]:
        try: prof(f)
        except Exception as e: print('ERR',f,e,flush=True)
