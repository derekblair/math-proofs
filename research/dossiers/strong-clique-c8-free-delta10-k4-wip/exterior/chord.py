# Long-cycle chord search (native, Neon review pending). Claim: no C8-free graph on n vertices with min degree >= dmin
# contains a cycle on vertices 0..L-1 (in order). Disjoint branching: pick the lowest-index vertex v with deg < dmin; its
# next neighbour is some w among allowed candidates; branch w1, w2, ... with earlier ones forbidden. Leaves:
#   'C8' : explicit 8-cycle among included edges;  'DEG': some vertex has deg + #allowed-candidates < dmin.
import sys, itertools
sys.setrecursionlimit(10000)
def c8_through(adj,a,b,n):
    # find an 8-cycle using edge ab: path b..a with 8 vertices
    path=[b]; seen={b,a}
    def dfs(x):
        if len(path)==7:
            return a in adj[x]
        for y in adj[x]:
            if y not in seen:
                seen.add(y); path.append(y)
                if dfs(y): return True
                path.pop(); seen.discard(y)
        return False
    if dfs(b): return [a]+path
    return None
def run(n,L,dmin,emit=False):
    adj=[set() for _ in range(n)]
    for i in range(L): adj[i].add((i+1)%L); adj[(i+1)%L].add(i)
    forb=set()
    stats={'nodes':0,'C8':0,'DEG':0}
    leaves=[]
    def cand(v):
        return [w for w in range(n) if w!=v and w not in adj[v] and (min(v,w),max(v,w)) not in forb]
    def rec(depth):
        stats['nodes']+=1
        for v in range(n):
            if len(adj[v])+len(cand(v))<dmin:
                stats['DEG']+=1; return
        defic=[v for v in range(n) if len(adj[v])<dmin]
        if not defic:
            raise Exception('SURVIVOR '+str([sorted(a) for a in adj]))
        v=defic[0]
        added=[]
        for w in cand(v):
            adj[v].add(w); adj[w].add(v)
            cyc=c8_through(adj,v,w,n)
            if cyc: stats['C8']+=1; stats['nodes']+=1
            else: rec(depth+1)
            adj[v].discard(w); adj[w].discard(v)
            e=(min(v,w),max(v,w)); forb.add(e); added.append(e)
        for e in added: forb.discard(e)
    # the fixed cycle itself must be C8-free: L != 8
    rec(0)
    return stats
if __name__=='__main__':
    n=int(sys.argv[1]); d=int(sys.argv[2])
    for L in range(9,n+1):
        print(n,d,L,run(n,L,d),flush=True)
