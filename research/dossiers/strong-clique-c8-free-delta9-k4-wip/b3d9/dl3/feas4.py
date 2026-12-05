import sys, itertools, time
n=int(sys.argv[1]); LIM=int(sys.argv[2]); D=int(sys.argv[3]); START=D
FULL=(1<<n)-1
def popc(x): return bin(x).count('1')
def cyc_through(adj,v,w):
    # simple cycle using edge v-w of length 8..n  <=> path w..v avoiding edge, with 8..n vertices
    def dfs(x,mask,ln):
        if x==v: return ln>=8
        if ln>=n: return False
        m=adj[x]&~mask
        while m:
            y=(m&-m).bit_length()-1; m&=m-1
            if x==w and y==v: continue
            if dfs(y,mask|1<<y,ln+1): return True
        return False
    return dfs(w,1<<w,1)
def cl(adj,c): return all((adj[a]>>b)&1 for a,b in itertools.combinations(c,2))
def ec(adj,c): return sum(1 for a,b in itertools.combinations(c,2) if (adj[a]>>b)&1)
def dense_through(adj,v,w):
    rest=[x for x in range(n) if x!=v and x!=w]
    # K4 containing v,w disjoint from another K4
    for p in itertools.combinations(rest,2):
        A=(v,w)+p
        if cl(adj,A):
            R=[x for x in range(n) if x not in A]
            for B in itertools.combinations(R,4):
                if cl(adj,B): return True
    # K5-e containing v,w, disjoint K3 ; or K3 containing v,w, disjoint K5-e
    for p in itertools.combinations(rest,3):
        A=(v,w)+p
        if ec(adj,A)>=9:
            R=[x for x in range(n) if x not in A]
            for B in itertools.combinations(R,3):
                if cl(adj,B): return True
    for x in rest:
        if (adj[v]>>x)&1 and (adj[w]>>x)&1:
            R=[y for y in range(n) if y not in (v,w,x)]
            for B in itertools.combinations(R,5):
                if ec(adj,B)>=9: return True
    for p in itertools.combinations(rest,5):
        if ec(adj,(v,w)+p)>=18: return True
    return False
nodes=0; leaves={'deg':0,'cyc':0,'dense':0}; surv=[]; t0=time.time()
def rec(adj,non,newe):
    global nodes
    nodes+=1
    if nodes%200000==0: print("prog",nodes,leaves,len(surv),round(time.time()-t0),flush=True)
    if nodes>LIM: print("LIMIT",nodes,leaves,len(surv)); sys.exit()
    if newe:
        v,w=newe
        if cyc_through(adj,v,w): leaves['cyc']+=1; return
        if dense_through(adj,v,w): leaves['dense']+=1; return
    best=None
    for v in range(n):
        d=popc(adj[v]); und=FULL&~adj[v]&~non[v]&~(1<<v)
        if d+popc(und)<4: leaves['deg']+=1; return
        if d>D: leaves['deg']+=1; return
        if d<4 and (best is None or popc(und)-(4-d)<best[0]): best=(popc(und)-(4-d),v,und)
    if best is None: surv.append(list(adj)); return
    _,v,und=best
    w=(und&-und).bit_length()-1
    a=list(adj); a[v]|=1<<w; a[w]|=1<<v
    rec(a,non,(v,w))
    b=list(non); b[v]|=1<<w; b[w]|=1<<v
    rec(adj,b,None)
adj=[0]*n
for i in range(1,START+1): adj[0]|=1<<i; adj[i]|=1
non=[0]*n
for j in range(D+1,n): non[0]|=1<<j; non[j]|=1
rec(adj,non,None)
print("DONE n",n,"nodes",nodes,"leaves",leaves,"surv",len(surv),"t",round(time.time()-t0,1))
for s in surv[:10]: print(s)
