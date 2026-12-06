# (3,4) list-free route (native, Neon review pending). Claim: every C8-free, dense-free graph Q on 9 vertices with >= 20 edges
# that HAS an admissible pair (S,T) [S,T 7-path-free, S|T a vertex cover, no 6-vertex path p..p' with p in S, p' in T,
# p != p'] is hub-type. Fix the pair by relabelling: S&T = 0..s0-1, S-T next s1, T-S next t1, R = rest (independent).
# Branch on edges (first undecided pair in a fixed order: include / exclude); an undecided pair is forbidden as soon as
# adding it creates a witness (C8, 7-path inside S or inside T, 6-path S-T, 7-set with >= 18 edges). Leaves: count
# (included + undecided < E), or complete (all decided) => survivor, reported.
import sys, itertools
sys.setrecursionlimit(10000)
n=9; E=int(sys.argv[1]) if len(sys.argv)>1 else 20
def paths_from(adj,a,length,targets_ok):
    # is there a path with `length` vertices starting at a whose end satisfies targets_ok(end)? (through any edges)
    res=[]
    def dfs(x,seen,l):
        if l==length:
            return targets_ok(x)
        for y in range(n):
            if adj[x]>>y&1 and not seen>>y&1:
                if dfs(y,seen|1<<y,l+1): return True
        return False
    return dfs(a,1<<a,1)
def witness(adj,u,v,S,T):
    # any bad structure using edge uv (adj already contains uv)
    # C8 through uv: path v..u with 8 vertices avoiding nothing
    def path_uv(a,b,length,avoid=0):
        def dfs(x,seen,l):
            if l==length: return x==b
            for y in range(n):
                if adj[x]>>y&1 and not seen>>y&1:
                    if y==b and l+1!=length: continue
                    if dfs(y,seen|1<<y,l+1): return True
            return False
        return dfs(a,1<<a,1)
    # C8 containing edge uv = path u..v with 8 vertices using other edges; simpler: path from v to u of 8 vertices not using uv directly
    adj[u]&=~(1<<v); adj[v]&=~(1<<u)
    bad=path_uv(v,u,8)
    adj[u]|=1<<v; adj[v]|=1<<u
    if bad: return 'C8'
    # 7-vertex path between two S vertices (or two T vertices) using uv; 6-vertex path S-T distinct
    # brute force: enumerate all simple paths through edge uv of length L: left part from u, right part from v
    def ends(start,block,maxl):
        out={}
        def dfs(x,seen,l):
            out.setdefault(l,[]).append((x,seen))
            if l==maxl: return
            for y in range(n):
                if adj[x]>>y&1 and not seen>>y&1: dfs(y,seen|1<<y,l+1)
        dfs(start,block|1<<start,1)
        return out
    L=ends(u,1<<v,6); R=ends(v,1<<u,6)
    for lu in L:
        for lv in R:
            tot=lu+lv
            if tot not in (6,7): continue
            for x,sx in L[lu]:
                for y,sy in R[lv]:
                    if sx&sy: continue
                    if tot==7 and ((S>>x&1 and S>>y&1) or (T>>x&1 and T>>y&1)): return 'P7'
                    if tot==6 and x!=y and ((S>>x&1 and T>>y&1) or (T>>x&1 and S>>y&1)): return 'P6'
    # dense 7-set containing u,v
    others=[w for w in range(n) if w not in (u,v)]
    for rest in itertools.combinations(others,5):
        W=[u,v,*rest]; m=0
        for i in range(7):
            for j in range(i+1,7):
                if adj[W[i]]>>W[j]&1: m+=1
        if m>=18: return 'DENSE'
    return None
def hubtype(adj):
    for H in itertools.combinations(range(n),3):
        Hm=sum(1<<h for h in H); Lv=[w for w in range(n) if w not in H]
        if all((adj[a]&~Hm)==0 for a in Lv): return True
    return False
def run(s0,s1,t1):
    S=(1<<(s0+s1))-1; T=((1<<s0)-1)|(((1<<t1)-1)<<(s0+s1)); C=S|T; Rm=((1<<n)-1)&~C
    pairs=[(a,b) for a in range(n) for b in range(a+1,n) if not (Rm>>a&1 and Rm>>b&1)]
    adj=[0]*n; st={'nodes':0,'surv':0,'nonhub':0}
    state=['u']*len(pairs)  # u undecided, i in, x out
    def rec(k,ne,nu):
        st['nodes']+=1
        if ne+nu<E: return
        # forbid undecided pairs that create witnesses
        newx=[]
        for i in range(len(pairs)):
            if state[i]=='u':
                a,b=pairs[i]; adj[a]|=1<<b; adj[b]|=1<<a
                w=witness(adj,a,b,S,T)
                adj[a]&=~(1<<b); adj[b]&=~(1<<a)
                if w: state[i]='x'; newx.append(i)
        nu2=nu-len(newx)
        try:
            if ne+nu2<E: return
            i=next((j for j in range(len(pairs)) if state[j]=='u'),None)
            if i is None:
                st['surv']+=1
                if not hubtype(adj): st['nonhub']+=1; print('NONHUB',s0,s1,t1,[bin(x) for x in adj],flush=True)
                return
            a,b=pairs[i]
            state[i]='i'; adj[a]|=1<<b; adj[b]|=1<<a; rec(k+1,ne+1,nu2-1)
            adj[a]&=~(1<<b); adj[b]&=~(1<<a); state[i]='x'; rec(k+1,ne,nu2-1); state[i]='u'
        finally:
            for j in newx: state[j]='u'
    rec(0,0,len(pairs)); return st
if __name__=='__main__':
    tot={'nodes':0,'surv':0,'nonhub':0}
    for s0 in range(n+1):
        for s1 in range(n+1-s0):
            for t1 in range(min(s1,n-s0-s1)+1):   # WLOG |T-S| <= |S-T|
                r=n-s0-s1-t1
                # R independent, each R vertex has <= |C| nbrs: quick count bound
                c=n-r; maxe=c*(c-1)//2+r*c
                if maxe<E: continue
                st=run(s0,s1,t1); print(s0,s1,t1,st,flush=True)
                for k in tot: tot[k]+=st[k]
    print('TOTAL',tot)
