# feasibility: count DFS nodes for "n-vertex graph, delta>=4, no cycle of length 8..n, no disjoint K4+K4, no disjoint K5-e + K3" => False
import sys, itertools, time
n=int(sys.argv[1]); LIM=int(sys.argv[2])
pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
def has_cycle_len(adj, Ls):
    # search simple cycles with length in Ls using DFS from smallest vertex
    for s in range(n):
        stack=[(s,[s],1<<s)]
        while stack:
            v,path,mask=stack.pop()
            for w in range(s+1,n) if False else range(n):
                if not (adj[v]>>w)&1: continue
                if w==s and len(path) in Ls and len(path)>=3: return path
                if w>s and not (mask>>w)&1 and len(path)<max(Ls):
                    stack.append((w,path+[w],mask|1<<w))
    return None
def cliques(adj,k):
    return [c for c in itertools.combinations(range(n),k) if all((adj[a]>>b)&1 for a,b in itertools.combinations(c,2))]
def k5m(adj):
    out=[]
    for c in itertools.combinations(range(n),5):
        miss=sum(1 for a,b in itertools.combinations(c,2) if not (adj[a]>>b)&1)
        if miss<=1: out.append(set(c))
    return out
def dense_bad(adj):
    k4=[set(c) for c in cliques(adj,4)]
    for a,b in itertools.combinations(k4,2):
        if not a&b: return True
    k3=[set(c) for c in cliques(adj,3)]
    for a in k5m(adj):
        for b in k3:
            if not a&b: return True
    return False
nodes=0; leaves={'deg':0,'cyc':0,'dense':0}; surv=[]
t0=time.time()
def rec(idx, adj, non):
    global nodes
    nodes+=1
    if nodes>LIM: raise SystemExit("LIMIT nodes=%d leaves=%s"%(nodes,leaves))
    for v in range(n):
        pos=bin(adj[v]).count('1')+sum(1 for w in range(n) if w!=v and not (adj[v]>>w)&1 and not (non[v]>>w)&1)
        if pos<4: leaves['deg']+=1; return
    if has_cycle_len(adj, set(range(8,n+1))): leaves['cyc']+=1; return
    if dense_bad(adj): leaves['dense']+=1; return
    if idx==len(pairs): surv.append(list(adj)); return
    i,j=pairs[idx]
    a=list(adj); a[i]|=1<<j; a[j]|=1<<i
    rec(idx+1,a,non)
    b=list(non); b[i]|=1<<j; b[j]|=1<<i
    rec(idx+1,adj,b)
rec(0,[0]*n,[0]*n)
print("n",n,"nodes",nodes,"leaves",leaves,"surv",len(surv),"t",round(time.time()-t0,1))
