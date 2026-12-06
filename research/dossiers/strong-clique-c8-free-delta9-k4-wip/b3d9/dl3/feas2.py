# DeltaLe3 feasibility: tree search "n-vertex H, delta>=4 => cycle of length 8..n, or 2 disjoint K4, or disjoint K5-e + K3, or 7-set with >=18 edges"
import sys, itertools, time
n=int(sys.argv[1]); LIM=int(sys.argv[2])
FULL=(1<<n)-1
def popc(x): return bin(x).count('1')
def find_cycle(adj):
    Ls=range(8,n+1)
    for s in range(n):
        stack=[(s,1<<s,1)]
        # DFS paths starting at s with all other vertices > s
        def dfs(v,mask,ln,path):
            if ln>=8 and (adj[v]>>s)&1: return path
            if ln==n: return None
            m=adj[v]&~mask&(FULL^((1<<(s+1))-1))
            while m:
                w=(m&-m).bit_length()-1; m&=m-1
                r=dfs(w,mask|1<<w,ln+1,path+[w])
                if r: return r
            return None
        r=dfs(s,1<<s,1,[s])
        if r: return r
    return None
def is_clique(adj,c): return all((adj[a]>>b)&1 for a,b in itertools.combinations(c,2))
def dense(adj):
    k4=[set(c) for c in itertools.combinations(range(n),4) if is_clique(adj,c)]
    for a,b in itertools.combinations(k4,2):
        if not a&b: return ('k4',a,b)
    k3=[set(c) for c in itertools.combinations(range(n),3) if is_clique(adj,c)]
    for c in itertools.combinations(range(n),5):
        if sum(1 for a,b in itertools.combinations(c,2) if (adj[a]>>b)&1)>=9:
            for b in k3:
                if not set(c)&b: return ('k5m',c,b)
    for c in itertools.combinations(range(n),7):
        if sum(1 for a,b in itertools.combinations(c,2) if (adj[a]>>b)&1)>=18: return ('d7',c)
    return None
nodes=0; leaves={'deg':0,'cyc':0,'dense':0}; surv=[]
def rec(adj,non):
    global nodes
    nodes+=1
    if nodes>LIM: raise SystemExit("LIMIT nodes=%d leaves=%s surv=%d"%(nodes,leaves,len(surv)))
    best=None
    for v in range(n):
        d=popc(adj[v]); und=FULL&~adj[v]&~non[v]&~(1<<v)
        if d+popc(und)<4: leaves['deg']+=1; return
        if d<4 and (best is None or popc(und)-(4-d)<best[0]): best=(popc(und)-(4-d),v,und)
    if find_cycle(adj): leaves['cyc']+=1; return
    if dense(adj): leaves['dense']+=1; return
    if best is None: surv.append(list(adj)); return
    _,v,und=best
    w=(und&-und).bit_length()-1
    a=list(adj); a[v]|=1<<w; a[w]|=1<<v
    rec(a,non)
    b=list(non); b[v]|=1<<w; b[w]|=1<<v
    rec(adj,b)
adj=[0]*n
for i in range(1,5): adj[0]|=1<<i; adj[i]|=1
t0=time.time()
rec(adj,[0]*n)
print("n",n,"nodes",nodes,"leaves",leaves,"surv",len(surv),"t",round(time.time()-t0,1))
for s in surv[:5]: print(s)
