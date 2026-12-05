# generate DeltaLe3 trees (max-degree normalised) with witnesses; output pickled nested tuples
import sys, itertools, pickle
sys.setrecursionlimit(10000)
n=int(sys.argv[1]); D=int(sys.argv[2]); out=sys.argv[3]; E=int(sys.argv[4]) if len(sys.argv)>4 else 0; L=int(sys.argv[5]) if len(sys.argv)>5 else 4
FULL=(1<<n)-1
def popc(x): return bin(x).count('1')
def cyc_through(adj,v,w):
    def dfs(x,mask,path):
        if x==v: return path if len(path)>=8 else None
        if len(path)>=n: return None
        m=adj[x]&~mask
        while m:
            y=(m&-m).bit_length()-1; m&=m-1
            if x==w and y==v: continue
            r=dfs(y,mask|1<<y,path+[y])
            if r: return r
        return None
    return dfs(w,1<<w,[w])
def cl(adj,c): return all((adj[a]>>b)&1 for a,b in itertools.combinations(c,2))
def ec(adj,c): return sum(1 for a,b in itertools.combinations(c,2) if (adj[a]>>b)&1)
def k5order(adj,c):
    miss=[(a,b) for a,b in itertools.combinations(c,2) if not (adj[a]>>b)&1]
    if not miss: return list(c)
    a,b=miss[0]; return [x for x in c if x not in (a,b)]+[a,b]
def dense_through(adj,v,w):
    rest=[x for x in range(n) if x!=v and x!=w]
    for p in itertools.combinations(rest,2):
        A=(v,w)+p
        if cl(adj,A):
            R=[x for x in range(n) if x not in A]
            for B in itertools.combinations(R,4):
                if cl(adj,B): return ('k4',list(A),list(B))
    for p in itertools.combinations(rest,3):
        A=(v,w)+p
        if ec(adj,A)>=9:
            R=[x for x in range(n) if x not in A]
            for B in itertools.combinations(R,3):
                if cl(adj,B): return ('k53',k5order(adj,A),list(B))
    for x in rest:
        if (adj[v]>>x)&1 and (adj[w]>>x)&1:
            R=[y for y in range(n) if y not in (v,w,x)]
            for B in itertools.combinations(R,5):
                if ec(adj,B)>=9: return ('k53',k5order(adj,B),[v,w,x])
    for p in itertools.combinations(rest,5):
        if ec(adj,(v,w)+p)>=18: return ('d7',[v,w]+list(p))
    return None
nodes=0
def rec(adj,non,newe):
    global nodes
    nodes+=1
    if newe:
        v,w=newe
        c=cyc_through(adj,v,w)
        if c: return ('cyc',c)
        d=dense_through(adj,v,w)
        if d: return d
    best=None
    tot=sum(min(D,popc(adj[v])+popc(FULL&~adj[v]&~non[v]&~(1<<v))) for v in range(n))
    if tot<2*E: return ('few',)
    for v in range(n):
        d=popc(adj[v]); und=FULL&~adj[v]&~non[v]&~(1<<v)
        if d+popc(und)<L: return ('lo',v)
        if d>D: return ('hi',v)
        if d<L and (best is None or popc(und)-(L-d)<best[0]): best=(popc(und)-(L-d),v,und)
    if best is None:
        if E==0: raise Exception("SURVIVOR %s"%adj)
        pr=[(v,w) for v in range(n) for w in range(v+1,n) if not (adj[v]>>w)&1 and not (non[v]>>w)&1]
        if not pr: raise Exception("SURVIVOR %s"%adj)
        v,w=pr[0]
        a=list(adj); a[v]|=1<<w; a[w]|=1<<v
        t1=rec(a,non,(v,w))
        b=list(non); b[v]|=1<<w; b[w]|=1<<v
        t2=rec(adj,b,None)
        return ('split',v,w,t1,t2)
    _,v,und=best
    cands=[x for x in range(n) if (und>>x)&1]
    w=min(cands,key=lambda x:(popc(FULL&~adj[x]&~non[x]&~(1<<x))-max(0,L-popc(adj[x])),x))
    a=list(adj); a[v]|=1<<w; a[w]|=1<<v
    t1=rec(a,non,(v,w))
    b=list(non); b[v]|=1<<w; b[w]|=1<<v
    t2=rec(adj,b,None)
    return ('split',v,w,t1,t2)
adj=[0]*n
for i in range(1,D+1): adj[0]|=1<<i; adj[i]|=1
non=[0]*n
for j in range(D+1,n): non[0]|=1<<j; non[j]|=1
t=rec(adj,non,None)
pickle.dump({'n':n,'D':D,'E':E,'L':L,'tree':t},open(out,'wb'))
print("n",n,"D",D,"nodes",nodes)
