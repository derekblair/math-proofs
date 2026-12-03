from itertools import product, combinations
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json, numpy as np,runpy,subprocess,tempfile
root=Path(__file__).resolve().parent
R=runpy.run_path(str(root/'rank-four-distance148-odd.py'))
A,Z,H=R['A'],R['Z'],np.array(R['R']['H'],dtype=np.int16)

pencil=runpy.run_path(str(root/'rank-four-m20-even-pencil.py'))
B=np.ones((1<<15,16),dtype=np.int64)
B[:,1:]=1-2*((np.arange(len(B))[:,None]>>np.arange(15))&1)
P={}
for k in (2,4,6):
    forms=set()
    for S in pencil['supports'](k):
        amp=np.full(16,12,dtype=np.int64)
        amp[list(S)]=4
        W=B*amp
        J=pencil['inverse'](W[W.sum(1)==0],0)
        forms.update(tuple(sorted(Counter(map(int,abs(row))).items())) for row in J)
    P[k]=[dict(f) for f in sorted(forms)]
assert [len(P[k]) for k in (2,4,6)]==[3,7,9]

G=R['symmetries']()
C=14
sets={65535^((1<<a)|(1<<b)) for a,b in combinations(range(16),2)}
assert len(sets)==120
V={}
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"replay-bank"
    subprocess.run(["c++","-O3","-std=c++20",str(root/'rank-four-m20-even-bank.cpp'),"-o",str(exe)],check=True)
    proc=subprocess.run([str(exe)],input="0\n",capture_output=True,text=True,check=True)
for line in proc.stdout.splitlines():
    m,*cols=map(int,line.split()); d=np.array(cols,dtype=np.uint64)
    V[m]=(d[:,None]>>np.arange(0,64,4,dtype=np.uint64))&15

def masks(K):
    z=[a for a in range(16) if K>>a&1]
    out={}
    for m,r in V.items():
        q=r[((r[:,z]==1)|(r[:,z]==2)).all(1)]
        if len(q):
            out[m]=q
    return out

def transform(m,g):return sum(1<<g[a] for a in range(16) if m>>a&1)
pat=set()
for n in range(1,4):
 for I in combinations(A,n):
    for k in product((2,4,6),repeat=n):
       if sum(k)>6:continue
       K=tuple(dict(zip(I,k)).get(a,0) for a in range(16))
       pat.add(min(tuple(K[g[a]] for a in range(16)) for g in G))
cases=[]
for K in sorted(pat):
    active=tuple(a for a in A if K[a]); coord=Z+active
    T=np.array(list(product((-1,0,1),repeat=len(coord))),dtype=np.int16)
    u=((T@H[list(coord),:]+1)%3)-1
    w=np.count_nonzero(u,axis=1); J=abs(u@H)
    sel=w%2==0
    for a in active:sel&=np.isin(J[:,a],sorted({x for v in P[K[a]] for x in v}))
    u=u[sel];J=J[sel];w=w[sel]
    us=(u!=0)@(1<<np.arange(16))
    keys=[(a,j) for a in active for j in sorted({x for v in P[K[a]] for x in v})]
    X=np.c_[J*J,w,np.ones(len(J),dtype=int),*[(J[:,a]==j) for a,j in keys]]
    D={(int(m),tuple(x)) for m,x in zip(us,X)}
    h0=16-2*sum(K)
    zs=[z for z in product((0,4,8,12),repeat=6) if sum(z)==h0 and z[0]>=4]
    E=[]
    for ps in product(*(P[K[a]] for a in active)):
     for zz in zs:
       U=[144-8*K[a] if a in A else 64-4*zz[Z.index(a)] for a in range(16)]
       U+=[110,15]+[ps[active.index(a)].get(j,0)-int(j==0) for a,j in keys]
       E.append(tuple(U))
    same=[g for g in G if all(K[g[a]]==K[a] for a in range(16))]
    reps={min(transform(m,g) for g in same) for m in sets}
    cases.append((K,D,E,reps))

def check(X,E,c):
    assert c and len({i for i,_ in c})==len(c)
    assert all(0<=i<len(E[0]) for i,_ in c)
    assert all(sum(int(r[i])*a for i,a in c)>=0 for r in X)
    assert all(sum(int(e[i])*a for i,a in c)<0 for e in E)

def vcounts():
    out={}
    for k in (1,3,5):
        F=set()
        for n2 in range(k+1):
            if (20-k-n2)%3:continue
            n10=(20-k-n2)//3
            for S in pencil['supports'](k):
                C=list(combinations(sorted(set(range(16))-set(S)),n10))
                W=np.full((len(C),16),-14,dtype=np.int64)
                W[:,list(S)]=-6
                W[np.arange(len(W))[:,None],np.asarray(C)] = 10
                for T in combinations(S,n2):
                    X=W.copy()
                    if T:X[:,list(T)]=2
                    J=pencil['inverse'](X,-4)[:,1:]
                    F.update(tuple(sorted(Counter(map(int,abs(r))).items())) for r in J)
        out[k]=[dict(r) for r in F]
    assert {k:len(v) for k,v in out.items()}=={1:1,3:2,5:5}
    return out

def verify():
    info=json.loads((root/'rank-four-m20-even-certs.json').read_text())
    cb=info['coefficients']; assignments=iter(info['assignments'])
    ext=json.loads((root/'rank-four-m20-even-refinement-certs.json').read_text())
    ext={tuple(x):y for x,y in ext}
    Vc=vcounts()
    cnt=Counter()
    for M in sorted(set.union(*(t[3] for t in cases))):
        v=masks(M)
        Ka=[a for a in range(16) if M>>a&1]
        Q=[a for a in range(16) if not(M>>a&1)]
        vs={m:{tuple(int(y==2) for y in r[Ka]) for r in rr} for m,rr in v.items()}
        for oi,(K,Ds,Es,reps) in enumerate(cases):
            if M not in reps:continue
            X={x+r for m,x in Ds for r in vs.get(m,())}
            if not X: continue
            E=[e+(6,)*C for e in Es]
            lim=tuple(max(e[i] for e in E) for i in range(len(E[0])))
            X=[r for r in X if all(a<=b for a,b in zip(r,lim))]
            i,j,ls=next(assignments)
            assert (i,j)==(oi,M)
            if isinstance(ls,int):
                check(X,E,cb[ls]);cnt['common']+=1
                continue
            assert len(ls)==len(E)
            for j,(e,cc) in enumerate(zip(E,ls)):
                if cc>=0:
                    Y=[r for r in X if all(a<=b for a,b in zip(r,e))]
                    check(Y,[e],cb[cc]);cnt['individual']+=1
                    continue
                key=(sum(1<<a for a in range(16) if K[a]),M,j)
                certs={tuple(x):y for x,y in ext.pop(key)}
                cnt['refined']+=1
                for a,b in ((1,5),(5,1),(3,3)):
                    for f in Vc[a]:
                        for g in Vc[b]:
                            names=tuple(f.items())+tuple(g.items())
                            vv={}
                            for m in {m for m,x in Ds}&v.keys():
                                rr=v[m]
                                rr=rr[np.isin(rr[:,Q[0]],np.array(list(f))//2)&np.isin(rr[:,Q[1]],np.array(list(g))//2)]
                                vv[m]=[(tuple(int(r[z]==2) for z in Ka)+tuple(int(2*r[Q[0]]==i) for i in f)+tuple(int(2*r[Q[1]]==i) for i in g)) for r in rr]
                            E1=e+tuple(f.values())+tuple(g.values())
                            X1={x+r for m,x in Ds for r in vv.get(m,())}
                            X1=[r for r in X1 if all(a<=b for a,b in zip(r,E1))]
                            c=certs.pop(tuple(t for pair in names for t in pair))
                            check(X1,[E1],c);cnt['full totals']+=1
                assert not certs
    assert next(assignments,None) is None and not ext
    assert cnt['common']==397 and cnt['refined']==72 and cnt['full totals']==1008
    print(dict(cnt))
if __name__=='__main__':verify()
