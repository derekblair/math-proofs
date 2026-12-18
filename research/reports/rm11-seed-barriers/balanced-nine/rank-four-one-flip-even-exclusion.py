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
C=8
sig=np.array([1-2*R['R']['q'](a) for a in range(16)])
eps=sig@H//4
E=[tuple(a for a in range(16) if sig[a]*eps[x]*H[a,x]==1) for x in range(16)]
assert all(len(t)==10 for t in E)
sets={sum(1<<a for a in t) for Q in E for t in combinations(Q,C)}
assert len(sets)==720
V={}
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"replay-bank"
    subprocess.run(["c++","-O3","-std=c++20",str(root/'rank-four-one-flip-even-bank.cpp'),"-o",str(exe)],check=True)
    proc=subprocess.run([str(exe)],input="1\n",capture_output=True,text=True,check=True)
for line in proc.stdout.splitlines():
    m,*cols=map(int,line.split()); d=np.array(cols,dtype=np.uint64)
    assert m not in V
    V[m]= (d&65535,(d>>16)&65535,d>>32)
# For each column allowing 0/6/12 the large mask alone is insufficient.
# mode=1 uses ternary eligibility and count of magnitude 12 only at this stage.
def masks(K):
    b=np.array([sum(1<<i for i in range(16) if K>>i&1)],dtype=np.uint64)[0]
    return {m: np.unique(((d&b)|((e&b)<<16))[ok&b==b]) for m,(ok,d,e) in V.items() if np.any(ok&b==b)}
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

def verify():
    info=json.loads((root/'rank-four-one-flip-even-certs.json').read_text())
    uniq=info['coefficients']
    # Canonical order is outer mask then sorted active-count vector.
    pos=0;count=0
    for M in sorted(set.union(*(c[3] for c in cases))):
        v=masks(M)
        Ka=[a for a in range(16) if M>>a&1]
        for oi,(K,Ds,Es,reps) in enumerate(cases):
            if M not in reps:continue
            X={x+tuple(4*int(int(n)>>a&1)+int(int(n)>>(a+16)&1) for a in Ka) for m,x in Ds for n in v.get(m,())}
            if not X:
                continue
            E=[e+(4,)*C for e in Es]
            lim=tuple(max(e[i] for e in E) for i in range(len(E[0])))
            X=[r for r in X if all(a<=b for a,b in zip(r,lim))]
            i,j,t=info['assignments'][pos]
            assert (i,j)==(oi,M)
            c=uniq[t]
            assert c and len({i for i,_ in c})==len(c)
            assert all(0<=i<len(E[0]) for i,_ in c)
            assert all(sum(r[i]*a for i,a in c)>=0 for r in X)
            assert all(sum(e[i]*a for i,a in c)<0 for e in E)
            pos+=1;count+=len(E)
    assert pos==len(info['assignments'])==2057
    assert count==63873
    print('verified',pos,'joint separators ruling out',count,'exact integer totals')
if __name__=='__main__':verify()
