import random,itertools,collections
import modelg
from runq import run_g
def simple_paths(adj,n):
    P={}  # (a,b) -> set of vertex counts
    def dfs(start,cur,vis,l):
        P.setdefault((start,cur),set()).add(l)
        for w in adj[cur]:
            if w not in vis: dfs(start,w,vis|{w},l+1)
    for a in range(n): dfs(a,a,{a},1)
    return P
def ref(CQ,nq,F,m,lam,D,nu):
    S=modelg.setup(F,m,D,nu); PO=modelg.pathok_table(S)
    adj=[set() for _ in range(nq)]
    for x,y in CQ: adj[x].add(y); adj[y].add(x)
    P=simple_paths(adj,nq); lamS=[{u for u in range(nu) if (lam[a]>>u)&1} for a in range(nq)]
    # R4
    for a in range(nq):
        if len(lamS[a])+len(adj[a])>D: return 4
    k=[sum(1 for a in range(nq) if u in lamS[a]) for u in range(nu)]
    if any(k[u]>S['cap'][u] for u in range(nu)): return 4
    # R1
    for a in range(nq):
        for b in range(nq):
            for j in P.get((a,b),()):
                if j>7: continue
                for u in lamS[a]:
                    for v in lamS[b]:
                        if PO[v][u][8-j][j]: return 1
    w=[m[u]-k[u] for u in range(nu)]
    adm={}
    for u in range(nu):
        if w[u]<1: continue
        E=[(a,b) for a,b in CQ if u not in lamS[a] and u not in lamS[b]]
        L=[]
        for r in range(nq+1):
            for S_ in itertools.combinations(range(nq),r):
                Ss=set(S_)
                if any(a not in Ss and b not in Ss for a,b in E): continue
                bad=False
                for a in Ss:
                    for b in Ss:
                        if a!=b and 7 in P.get((a,b),()): bad=True
                    for b in range(nq):
                        for j in P.get((a,b),()):
                            if j<=6:
                                for v in lamS[b]:
                                    if PO[v][u][7-j][j+1]: bad=True
                if not bad: L.append(Ss)
        if not L: return 2
        adm[u]=L
    avail=sum(D-len(lamS[b])-len(adj[b]) for b in range(nq))
    for u in adm:
        if w[u]*min(len(s) for s in adm[u])>avail: return 5
    for u in adm:
        for v in adm:
            if v<u: continue
            if u==v and w[u]<2: continue
            if u!=v and not (w[u]>=2 or w[v]>=2): continue
            found=False
            for A in adm[u]:
                for B in adm[v]:
                    bad=False
                    for a in A:
                        for b in B:
                            for j in P.get((a,b),()):
                                if j<=5 and PO[v][u][6-j][j+2]: bad=True
                    if not bad: found=True;break
                if found:break
            if not found: return 3
    return 0
if __name__=='__main__':
    rng=random.Random(5); st=collections.Counter(); dis=[]
    for it in range(1500):
        nu=rng.choice([4,5]); nq=rng.randint(2,6)
        CQ=[(a,b) for a in range(nq) for b in range(a+1,nq) if rng.random()<0.5]
        if not CQ: continue
        pairs=[(a,b) for a in range(nu) for b in range(a+1,nu)]
        F=[p for p in pairs if rng.random()<0.5]
        D=rng.choice([6,8,10]); m=[rng.randint(3,D-1) for _ in range(nu)]
        lam=[rng.choice([0,0,1,2,4,rng.randrange(1<<nu)]) for _ in range(nq)]
        # SKIP ext closure (run_g returns EXT before label check): compare only if not cycle-closed
        S=modelg.setup(F,m,D,nu)
        if modelg.cycle_closed(S): continue
        r=ref(CQ,nq,F,m,lam,D,nu)
        st_,out=run_g(CQ,F,m,D,nu,label=lam)
        c=0 if st_=='LABELPASS' else int(st_.split(':')[1])
        st[(r==c,r)]+=1
        if r!=c: dis.append((CQ,F,m,lam,D,nu,r,c))
    print(dict(st)); print(dis[:3])
