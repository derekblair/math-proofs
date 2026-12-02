# ground-truth sampler: builds real (G,C) satisfying cell hypotheses, from the text of PROOF_K4D10 only
import random, itertools

class Inst:
    def __init__(s, F, CQ, nq, nw, D, rng, nu=4):
        s.nu=nu
        s.D=D; s.rng=rng
        s.n=nu+nq+nw; s.nq=nq; s.nw=nw
        s.adj=[set() for _ in range(s.n)]
        s.C=set()
        Fs={tuple(sorted(p)) for p in F}
        for a,b in itertools.combinations(range(s.nu),2):
            if (a,b) not in Fs: s.adj[a].add(b); s.adj[b].add(a)
        s.Ufixed=True
        s.CQ=[(nu+x,nu+y) for x,y in CQ]
        s.ok=True
    # C8 through edge (a,b): simple path a..b with 8 vertices avoiding direct edge usage
    def has_c8_with_edge(s,a,b):
        adj=s.adj
        # path of 7 edges from a to b not using edge a-b directly as first step: a - x1 ... x6 - b
        # DFS over 6 internal vertices
        vis=1<<a
        def dfs(cur,vis,depth):
            if depth==7:
                return b in adj[cur] and cur!=a  # cur is x6 ; need edge to b; path a..x6 then b
            for w in adj[cur]:
                if (vis>>w)&1 or w==b: continue
                if dfs(w,vis|1<<w,depth+1): return True
            return False
        # depth counts vertices placed incl a: a x1 .. x6 => 7 vertices placed then b
        def go(cur,vis,cnt):
            if cnt==7: return b in adj[cur]
            for w in adj[cur]:
                if (vis>>w)&1 or w==b: continue
                if go(w,vis|1<<w,cnt+1): return True
            return False
        return go(a,1<<a,1)
    def can_add_G(s,a,b):
        if a==b or b in s.adj[a]: return True  # already there
        if a<s.nu and b<s.nu: return False
        if len(s.adj[a])>=s.D or len(s.adj[b])>=s.D: return False
        s.adj[a].add(b); s.adj[b].add(a)
        bad=s.has_c8_with_edge(a,b)
        s.adj[a].discard(b); s.adj[b].discard(a)
        return not bad
    def add_G(s,a,b):
        s.adj[a].add(b); s.adj[b].add(a)
    def need_link(s,e,f):
        if set(e)&set(f): return False
        for x in e:
            for y in f:
                if y in s.adj[x]: return False
        return True
    def add_C(s,x,y):
        """add C-edge xy (also G-edge) and repair strong-clique by random G-edges. returns True/False; rolls back on failure"""
        snap=([set(a) for a in s.adj], set(s.C))
        e=(min(x,y),max(x,y))
        if e in s.C: return False
        if e[1] not in s.adj[e[0]]:
            if not s.can_add_G(*e):
                return False
            s.add_G(*e)
        s.C.add(e)
        ok=True
        others=[f for f in s.C if f!=e]
        s.rng.shuffle(others)
        for f in others:
            if s.need_link(e,f):
                opts=[(a,b) for a in e for b in f if not (a<s.nu and b<s.nu)]
                s.rng.shuffle(opts)
                done=False
                for a,b in opts:
                    if s.can_add_G(a,b):
                        s.add_G(a,b); done=True; break
                if not done: ok=False; break
        if not ok:
            s.adj,s.C=snap
            return False
        return True
    def real_check(s):
        """independent full verification of hypotheses"""
        n=s.n
        for v in range(n):
            if len(s.adj[v])>s.D: return 'deg'
        for e in s.C:
            if e[1] not in s.adj[e[0]]: return 'Cnotg'
        Cl=list(s.C)
        for e,f in itertools.combinations(Cl,2):
            if s.need_link(e,f): return 'notstrong'
        # brute C8-free
        for a in range(n):
            for b in s.adj[a]:
                if b>a and s.has_c8_with_edge(a,b): return 'C8'
        return 'ok'
    def nvec(s):
        out=[0]*s.nu
        for (x,y) in s.C:
            if x<s.nu and y>=s.nu: out[x]+=1
        return out
    def lam(s):
        return [sum(1<<u for u in range(s.nu) if u in s.adj[s.nu+i]) for i in range(s.nq)]

def sample(F,CQ,nq,nw,D,rng,steps=400,pc_in=0.2,bias=True,exhaust=True,nu=4):
    I=Inst(F,CQ,nq,nw,D,rng,nu)
    # Q C-edges first
    es=list(I.CQ); rng.shuffle(es)
    for (a,b) in es:
        if not I.add_C(a,b): return None
    # optional C_in edges
    for a,b in itertools.combinations(range(nu),2):
        if b in I.adj[a] and rng.random()<pc_in:
            I.add_C(a,b)
    outs=list(range(nu,I.n))
    for _ in range(steps):
        nv=I.nvec()
        if bias and rng.random()<0.7:
            m=min(nv); us=[u for u in range(nu) if nv[u]==m]
            u=rng.choice(us)
        else: u=rng.randrange(nu)
        o=rng.choice(outs)
        if (min(u,o),max(u,o)) in I.C: continue
        if len(I.adj[u])>=D: continue
        I.add_C(u,o)
    if exhaust:
        for _ in range(2):
            pairs=[(u,o) for u in range(nu) for o in outs]
            rng.shuffle(pairs)
            nv=I.nvec()
            pairs.sort(key=lambda p: nv[p[0]]+rng.random()*3)
            for u,o in pairs:
                if (min(u,o),max(u,o)) in I.C: continue
                if len(I.adj[u])>=D: continue
                I.add_C(u,o)
    return I
