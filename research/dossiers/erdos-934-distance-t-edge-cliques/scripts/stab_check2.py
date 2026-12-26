# Independent second checker (different code path): w by explicit enumeration of increasing paths,
# distances by Floyd-Warshall, classification recomputed from scratch. Checks the key consequence
#   (Δ-j)(Δ'^{t-1}/2+1) + (jΔ'^{t-1}-W_t) + δq + δe + δ* <= L(Δ) - |E(H)|   for every max-H-degree root.
from fractions import Fraction as Fr
import random, sys, itertools
def fw(n,adj):
    INF=10**6; d=[[INF]*n for _ in range(n)]
    for i in range(n):
        d[i][i]=0
        for k in adj[i]: d[i][k]=1
    for k in range(n):
        dk=d[k]
        for i in range(n):
            dik=d[i][k]
            if dik==INF: continue
            di=d[i]
            for x in range(n):
                if dik+dk[x]<di[x]: di[x]=dik+dk[x]
    return d
def check(adj,E,t):
    n=len(adj); d=fw(n,adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hn=[set() for _ in range(n)]
    for a,b in E: Hn[a].add(b); Hn[b].add(a)
    J=max(len(h) for h in Hn); worst=None
    for v in range(n):
        if len(Hn[v])!=J: continue
        U=sorted(Hn[v]); j=J
        # w(x) = number of paths u_i=p_1,...,p_m=x with d(v,p_k)=k (strictly increasing levels), for x at level t
        def paths_to_level(tlev):
            cnt={}
            def dfs(x,k):
                if k==tlev: cnt[x]=cnt.get(x,0)+1; return
                for y in adj[x]:
                    if d[v][y]==k+1: dfs(y,k+1)
            for u in U: dfs(u,1)
            return cnt
        w=paths_to_level(t)
        Wt=sum(w.values())
        At=[x for x in range(n) if d[v][x]==t and x in w]
        Ast=[x for x in At if w[x]>=j]; Ap=[x for x in At if w[x]<j]; Aps=set(Ap)
        m={a:sum(1 for y in Hn[a] if d[v][y]==t-1 and any(d[u][y]==t-2 for u in U)) for a in Ap}
        q={a:len(Hn[a]&Aps) for a in Ap}
        f={a:Fr(3*w[a]-2*m[a],2*(j-m[a])) for a in Ap}
        dq=sum((j-m[a]-q[a])*f[a] for a in Ap)
        de=sum(f[a]+f[b]-1 for a,b in E if a in Aps and b in Aps)
        ds=sum(Fr(3*w[a],2)-j for a in Ast)
        LD=Delta*sum(Dp**k for k in range(t-1))+Fr(3,2)*Delta*Dp**(t-1)
        lhs=(Delta-j)*(Fr(Dp**(t-1),2)+1)+(j*Dp**(t-1)-Wt)+dq+de+ds
        assert dq>=0 and ds>=0 and j*Dp**(t-1)-Wt>=0
        for a,b in E:
            if a in Aps and b in Aps: assert f[a]+f[b]>=1
        assert lhs<=LD-len(E), (lhs,LD,len(E))
        sl=LD-len(E)-lhs
        worst=sl if worst is None else min(worst,sl)
    return worst
if __name__=='__main__':
    import graphs as g
    from stab_random import rand_graph, greedy_clique
