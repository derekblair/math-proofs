# Round 47: random girth->=6 graph check of Lemma 47.1 (h-aware eps^(3,base) norm), pure Python.
# For a root v with exactly two p3=2 vertices (anchors) and no p3>=3 vertex in N3(v):
#   eps3_ij = sum_{z in N3(v), r_i(z)=1} r_j(z)(c_i(z)-2),  c_i(z) = sum_{x in N(z) cap N4(v)} f_x(i),
#   base_ij = sum_{same z} r_j(z)(4 - p3(z) - lat(z)),  ex = eps3 - base must be >= 0 entrywise,
#   claim: ||base||_F <= 4 if h = |A1 cap A2| <= 1, <= 4 sqrt2 if h = 2;  entries |base_ij| <= 2 per anchor.
# Also cross-checks r_i(z)=1 <=> d(u_i,z)=2 (the u_i-frame definition of eps^(3) in R10.3).
import sys, math, itertools
import numpy as np
PR=list(itertools.combinations(range(6),2))
_B=np.array([[1.0 if a in q else 0.0 for q in PR] for a in range(6)]).T     # 15x6: span of r 1^T + 1 r^T on pairs
_W=np.sqrt(2.0)   # Frobenius weight of a pair coordinate (both (i,j),(j,i))
def p0_explicit(D):
    d=np.array([D[i][j] for i,j in PR],float); Q,_=np.linalg.qr(_B); pr=d-Q@(Q.T@d)
    return float(_W*np.linalg.norm(pr))
def p0_formula(D):
    d=[D[i][j] for i,j in PR]; R=[sum(D[a][b] for b in range(6) if b!=a) for a in range(6)]
    return math.sqrt(max(0.0,2*sum(x*x for x in d)-0.5*sum(r*r for r in R)+sum(d)**2/5))
P0C={0:math.sqrt(56/5),1:math.sqrt(36/5),2:math.sqrt(96/5)}
_src=open('../r43/check_r9.py').read(); exec(_src[:_src.index('def check(')])   # bfs, randgraph, pg25 only (no r43 main)
def run(G,name):
    p0bad=[0]; p0n=[0]; tests=viol=frame=exneg=0; byh={0:0,1:0,2:0}; mx={0:0,1:0,2:0}
    for v in G:
        if len(G[v])!=6: continue
        d,L=bfs(G,v)
        if len(L)<5: continue
        nb=sorted(G[v],key=str); br={u:i for i,u in enumerate(nb)}
        N2=L[2]; N3=set(L[3]); N4=set(L[4]) if len(L)>4 else set()
        bry={y:[br[u] for u in G[y] if u in br][0] for y in N2}
        r={z:[0]*6 for z in N3}
        for z in N3:
            for y in G[z]:
                if d.get(y)==2: r[z][bry[y]]+=1
        p3={z:sum(r[z]) for z in N3}
        anc=[z for z in N3 if p3[z]>=2]
        if len(anc)!=2 or any(p3[z]!=2 for z in anc): continue
        if any(len(G[z])!=6 for z in anc): continue
        def f(x,i): return sum(r[z][i] for z in G[x] if z in N3)
        lat={z:sum(1 for t in G[z] if t in N3) for z in anc}
        base=[[0]*6 for _ in range(6)]; eps=[[0]*6 for _ in range(6)]
        du={i:bfs(G,nb[i])[0] for i in range(6)}
        for z in N3:
            for i in range(6):
                if (r[z][i]==1)!=(du[i].get(z)==2): frame+=1
        for z in anc:
            A=[i for i in range(6) if r[z][i]]
            for i in A:
                ci=sum(f(x,i) for x in G[z] if x in N4)
                for j in A:
                    if i==j: continue
                    eps[i][j]+=r[z][j]*(ci-2); base[i][j]+=r[z][j]*(4-p3[z]-lat[z])
        A1=set(i for i in range(6) if r[anc[0]][i]); A2=set(i for i in range(6) if r[anc[1]][i]); h=len(A1&A2)
        nrm=math.sqrt(sum(base[i][j]**2 for i in range(6) for j in range(6)))
        exneg+=sum(1 for i in range(6) for j in range(6) if eps[i][j]-base[i][j]<0)
        bound=4.0 if h<=1 else math.sqrt(32)
        pe=p0_explicit(base); pf=p0_formula(base); p0bad[0]+=abs(pe-pf)>1e-9
        if all(lat[z]==0 for z in anc): p0n[0]+=1; p0bad[0]+=abs(pe-P0C[h])>1e-9
        p0bad[0]+=(pe>bound+1e-12)
        tests+=1; byh[h]+=1; mx[h]=max(mx[h],nrm); viol+=(nrm>bound+1e-12)
    print(name,"roots tested",tests,"by h",byh,"max ||base||_F by h",{k:round(x,3) for k,x in mx.items()},
          "violations",viol,"ex<0",exneg,"frame mismatches",frame,"| P0: lat=0 roots",p0n[0],"P0 mismatches",p0bad[0],flush=True)
    return viol+exneg+frame+p0bad[0]
if __name__=="__main__":
    tot=0
    for n,seed in [(1500,1),(2000,2),(2500,3),(3000,4),(4000,5)]:
        tot+=run(randgraph(n,6,seed),"rand n=%d seed=%d"%(n,seed))
    print("TOTAL bad",tot)
