"""Exploratory exact-chart solver for the resonant lamps under large affine images."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from importlib.machinery import SourceFileLoader
qmod=SourceFileLoader('pol','other-slope-odd-period.py').load_module()
hnf,reduce,diff,fmt,seeds=qmod.sat2,qmod.reduce,qmod.diff,qmod.fmt,qmod.seeds
qmod.D=2
import json,sys
raw_step=qmod.step
slope=int(sys.argv[1])
maxmix=int(sys.argv[3])
def step(s,l):
    u,e,w,f=s
    v,j,z=raw_step((u,e,f),l,slope)
    return v,j,(w+(1-2*u)*(l==2))%2,z
def profile(word,origin=0):
    st=[(0,origin,0,())]
    for x in word:
        st.append(step(st[-1],x))
        if not -14<=st[-1][1]<=14:return None
    if st[0][:3]!=st[-1][:3]:return None
    U=set();cnt=set()
    for a,b in combinations(st[:-1],2):
        if a[:2]!=b[:2]:continue
        if a[2]!=b[2]:
            lo,hi=sorted((a,b),key=lambda v:v[2])
            cnt.add(diff(lo[3],hi[3]))
            continue
        d=diff(a[3],b[3])
        if not d:return None
        if d[0][1]<0:d=fmt({p:-c for p,c in d})
        U.add(d)
    return len(word),len(U),len(cnt),origin,word,st[-1][3],tuple(sorted(U)),((1,len(cnt)),)
def mitm(H,L,origin):
    start=(0,origin,0,());S=[start];seen={start};w=[];ends=defaultdict(list)
    @lru_cache(maxsize=80000)
    def key(s):return s[:3]+(reduce(H,s[3]),)
    def rec():
        for x in range(3):
            t=step(S[-1],x)
            if not -14<=t[1]<=14:continue
            d=key(t)
            if d in seen:continue
            if len(w)+1==L//2:
                for a,b in ends[d]:
                    if not any(x in seen for x in b):
                        p=profile(tuple(w)+(x,)+a[::-1],origin)
                        if p is not None and p[2]<=maxmix and not reduce(H,p[5]) and all(reduce(H,e) for e in p[6]):return p
                ends[d].append((tuple(w)+(x,),tuple(key(r) for r in S[1:])))
            else:
                S.append(t);w.append(x);seen.add(d)
                p=rec()
                if p:return p
                seen.remove(d);S.pop();w.pop()
    return rec()
def solve(budget):
    Pset=set()
    for path in [Path(f"affine-scale-{slope}.json")]:
        for e,w,_ in json.loads(path.read_text()):
            p=profile(tuple(w),e)
            if p:Pset.add(p)
    for p in seeds(slope):
        for e in (0,-1,1):
            q=profile(p[4],e)
            if q:Pset.add(q)
    P=sorted(p for p in Pset if p[2]<=maxmix);print("seeded",len(P),flush=True)
    seen={}
    def rec(H,depth=0):
        if H in seen:return True
        if len(seen)>=budget:
            print("budget",len(seen),depth,flush=True)
            return False
        if len(seen)%500==0:print("nodes",len(seen),depth,flush=True)
        seen[H]=None
        # A simple base C4 returns T b+v_e and is fixed at some b if v_e+Tv_e=0.
        levels=sorted({e for v in H for ((e,t),c) in v})
        for e in levels:
            if not reduce(H,(((e,0),1),((e,1),1))):
                seen[H]=("base",e),()
                return True
        p=next((p for p in P if not reduce(H,p[5]) and all(reduce(H,d) for d in p[6])),None)
        if p is None:
            for L in (4,8,16,32):
                for e in (0,-1,1):
                    p=mitm(H,L,e)
                    if p:break
                if p:break
            if p is None:
                print('stalled',len(seen),depth,H,flush=True)
                return False
            P.append(p);P.sort()
            print("fallback",len(seen),depth,p[:4],flush=True)
        sub=[]
        for d in p[6]:
            hh=hnf(H+tuple(tuple(((e,(t+j)%2),c) for (e,t),c in d) for j in range(2)))
            assert hh!=H
            sub.append(hh)
        seen[H]=p,sub
        return all(rec(h,depth+1) for h in sub)
    if not rec(()):raise SystemExit(1)
    ids={h:i for i,h in enumerate(seen)}
    out=[list(p) if p[0]=="base" else [p[3],list(p[4]),[ids[k] for k in hh]] for p,hh in seen.values()]
    Path(f'invol-two-variable-{slope}-{maxmix}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('certified',len(out),max(p[2] for p,_ in seen.values() if p[0]!='base'),flush=True)
if __name__=='__main__':solve(int(sys.argv[2]))
