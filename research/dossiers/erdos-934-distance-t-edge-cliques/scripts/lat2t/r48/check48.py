# Round 48: random girth->=6 check of Lemma 48.1 (P0-projected eps^(1), eps^(2,base)), pure Python + numpy.
# Per root v (cp3 = 0, no lateral edge between two p3>=2 vertices):
#   eps1_ij = -sum_{z in N3, r_i(z)=0} r_j(z) lam'_i(z),  lam'_i(z) = #{(b,t): b,t in N3, r_i(b)=1, bt,tz lateral}
#   eps2base_ij = sum_{z in N3, r_i(z)=0, z has a lateral nbr in branch i} r_j(z) (#{x in N(z) cap N4: f_x(i)>=1} - 2)
#   claims: ||P0 sym eps1|| <= sqrt(3/10) sum|eps1_ij|;
#           ||P0 sym eps2base|| <= 2 sqrt(6/5) * e11 + sqrt12 * e_anc   (e11 = p1-p1 lateral edges, e_anc = anchor-lateral)
#   plus |eps2base entries per (z,i)| <= 2.
import sys, math, itertools
import numpy as np
_src=open('../r43/check_r9.py').read(); exec(_src[:_src.index('def check(')])
PR=list(itertools.combinations(range(6),2))
_B=np.array([[1.0 if a in q else 0.0 for q in PR] for a in range(6)]).T; _Q,_=np.linalg.qr(_B)
def p0sym(D):
    d=np.array([(D[i][j]+D[j][i])/2 for i,j in PR],float); pr=d-_Q@(_Q.T@d); return float(math.sqrt(2)*np.linalg.norm(pr))
def run(G,name):
    v3=[0]; na=[0]; tests=v1=v2=vb=skip=0; tight1=tight2=0.0; byc=[0,0,0]
    for v in G:
        if len(G[v])!=6: continue
        d,L=bfs(G,v)
        if len(L)<5: continue
        nb=sorted(G[v],key=str); br={u:i for i,u in enumerate(nb)}
        N3=set(L[3]); N4=set(L[4])
        bry={y:[br[u] for u in G[y] if u in br][0] for y in L[2]}
        r={z:[0]*6 for z in N3}
        for z in N3:
            for y in G[z]:
                if d.get(y)==2: r[z][bry[y]]+=1
        p3={z:sum(r[z]) for z in N3}
        if any(p3[z]>=3 for z in N3): continue
        anc=set(z for z in N3 if p3[z]==2)
        if len(anc)>2: continue
        latE=set(frozenset((z,t)) for z in N3 for t in G[z] if t in N3)
        if any(all(w in anc for w in ed) for ed in latE): skip+=1; continue
        e_anc=sum(1 for ed in latE if any(w in anc for w in ed)); e11=len(latE)-e_anc
        def f(x,i): return sum(r[z][i] for z in G[x] if z in N3)
        E1=[[0]*6 for _ in range(6)]; E2=[[0]*6 for _ in range(6)]
        for z in N3:
            for i in range(6):
                if r[z][i]: continue
                lam=sum(1 for t in G[z] if t in N3 for b in G[t] if b in N3 and b!=z and r[b][i]==1)
                hasl=any(t in N3 and r[t][i] for t in G[z])
                bs=sum(1 for x in G[z] if x in N4 and f(x,i)>=1)-2
                if hasl and abs(bs)>2: vb+=1
                for j in range(6):
                    if j==i or not r[z][j]: continue
                    E1[i][j]-=r[z][j]*lam
                    if hasl: E2[i][j]+=r[z][j]*bs
        l1=sum(abs(E1[i][j]) for i in range(6) for j in range(6))
        a1=p0sym(E1); a2=p0sym(E2); b1=math.sqrt(0.3)*l1; b2=2*math.sqrt(1.2)*e11+math.sqrt(12)*e_anc; b2b=2*math.sqrt(1.2)*e11+math.sqrt(36/5)*e_anc
        tests+=1; byc[len(anc)]+=1; v1+=a1>b1+1e-9; v2+=a2>b2+1e-9; v3[0]+=a2>b2b+1e-9; na[0]+=(e_anc>0)
        if b1>0: tight1=max(tight1,a1/b1)
        if b2>0: tight2=max(tight2,a2/b2)
    print(name,"roots",tests,"by cp2",byc,"skipped(anchor-anchor lateral)",skip,"viol eps1",v1,"viol eps2",v2,"base>2",vb,
          "max ratio eps1 %.3f eps2 %.3f"%(tight1,tight2),"| 48.2: roots with anchor-lateral edges",na[0],"viol(6/sqrt5)",v3[0],flush=True)
    return v1+v2+vb+v3[0]
if __name__=="__main__":
    tot=0
    for n,seed in [(1500,1),(2000,2),(2500,3),(3000,4),(4000,5)]:
        tot+=run(randgraph(n,6,seed),"rand n=%d seed=%d"%(n,seed))
    print("TOTAL bad",tot)
