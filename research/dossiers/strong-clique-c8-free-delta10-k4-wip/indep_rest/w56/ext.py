import itertools, sys
from abs import graphs_on, orbits
def lower(n,cap,G,u):
    L=[[0]*u for _ in range(u)]
    for x,y in itertools.combinations(range(u),2):
        if not G.has_edge(x,y): L[x][y]=L[y][x]=max(0,min(n[x],n[y])-2)
    ch=True
    while ch:
        ch=False
        for x,y in itertools.combinations(range(u),2):
            for w in range(u):
                if w in (x,y): continue
                c=L[x][w]+L[y][w]-cap[w]
                if c>L[x][y]: L[x][y]=L[y][x]=c; ch=True
    return L
def cyc_templates(u):
    out=[]
    for k in range(3,u+1):
        for vs in itertools.combinations(range(u),k):
            first=vs[0]
            for perm in itertools.permutations(vs[1:]):
                if perm[0]>perm[-1]: continue
                cyc=(first,)+perm
                out.append([tuple(sorted((cyc[i],cyc[(i+1)%k]))) for i in range(k)])
    return out
_T={}
def closed_ext(n,cap,G,u):
    if u not in _T: _T[u]=cyc_templates(u)
    L=lower(n,cap,G,u)
    for es in _T[u]:
        k=len(es)
        F=[e for e in es if not G.has_edge(*e)]
        if any(L[a][b]<1 for a,b in F): continue
        Gd=[e for e in es if G.has_edge(*e) and L[e[0]][e[1]]>=1]
        need=8-k-len(F)
        if need<0 or need>len(Gd): continue
        for det in itertools.combinations(Gd,need):
            r=sorted(L[a][b] for a,b in F+list(det))
            if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
def bad_ext(G,u,eout):
    e=G.number_of_edges(); need=50-e-eout
    cap=[10-G.degree(v) for v in range(u)]
    if need>sum(cap): return None
    out=[]
    def rec(i,left,cur):
        if i==u-1:
            if 0<=left<=cap[i]:
                n=cur+[left]
                if not closed_ext(n,cap,G,u): out.append(tuple(n))
            return
        rest=sum(cap[i+1:])
        for x in range(max(0,left-rest),min(cap[i],left)+1): rec(i+1,left-x,cur+[x])
    rec(0,need,[])
    return out
if __name__=="__main__":
    u=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3])
    gs=graphs_on(u)
    for eo in range(lo,hi+1):
        tot=0;orb=0;lst=[]
        for G in gs:
            b=bad_ext(G,u,eo)
            if b:
                tot+=len(b); r=orbits(G,u,b); orb+=len(r)
                lst+= [(sorted(G.edges()),v) for v in r]
        print("EXT u=%d e_out=%d bad %d orbits %d"%(u,eo,tot,orb))
        for l in lst[:20]: print("   ",l)
