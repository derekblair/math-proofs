import itertools
E7=list(itertools.combinations(range(7),2))
def paths(adj,s,t,nverts):
    # exists simple path s->t with exactly nverts vertices
    def dfs(cur,vis,cnt):
        if cur==t: return cnt==nverts
        if cnt>=nverts: return False
        for w in range(7):
            if w not in vis and adj[cur][w]:
                if dfs(w,vis|{w},cnt+1): return True
        return False
    return dfs(s,{s},1)
badHC=0;badP=0;cases=0
for m in range(0,4):
    for M in itertools.combinations(E7,m):
        adj=[[a!=b and (min(a,b),max(a,b)) not in M for b in range(7)] for a in range(7)]
        cases+=1
        for s,t in itertools.combinations(range(7),2):
            if not paths(adj,s,t,7): badHC+=1
        for (u,v) in M:
            if not paths(adj,v,u,6): badP+=1
# also check what fails for |M|=4 (sharpness)
bad4=0
for M in itertools.combinations(E7,4):
    adj=[[a!=b and (min(a,b),max(a,b)) not in M for b in range(7)] for a in range(7)]
    for s,t in itertools.combinations(range(7),2):
        if not paths(adj,s,t,7): bad4+=1;break
print('cases',cases,'HC failures',badHC,'6-path failures (uv in M)',badP,'M of size 4 that are not Ham-connected:',bad4,'of',len(list(itertools.combinations(E7,4))))
