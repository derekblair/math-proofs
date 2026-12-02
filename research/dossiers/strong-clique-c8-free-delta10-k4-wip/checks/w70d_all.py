# Cell (|U|,T)=(7,0) at Delta=D (param): F nonempty, 0<=n_x<=D-6+dF(x), sum n >= 7D-41+|F| (|C|>=7(D-3)+1)
# admits a weight-8 cycle in K7 (w=1 on G-edges, 2 on F-edges) whose F-edges have an SDR, where r_xy = max(0,min(n_x,n_y)-2).
import itertools, sys, networkx as nx
D=int(sys.argv[1]) if len(sys.argv)>1 else 10
from networkx.generators.atlas import graph_atlas_g
V=range(7)
# all cycles of K7 of length 4..7 as vertex tuples (canonical)
cycles=[]
for L in range(3,8):
    for S in itertools.combinations(V,L):
        for p in itertools.permutations(S[1:]):
            if p[0]<p[-1]: cycles.append((S[0],)+p)
def ok(F,n):
    for c in cycles:
        L=len(c); es=[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L])) for i in range(L)]
        fe=[e for e in es if e in F]
        if L+len(fe)!=8: continue
        r=sorted(max(0,min(n[a],n[b])-2) for a,b in fe)
        if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
graphs=[g for g in graph_atlas_g() if g.number_of_nodes()==7 and g.number_of_edges()>=1]
print(len(graphs))
bad=0; worst=None
for g in graphs:
    F=set((min(a,b),max(a,b)) for a,b in g.edges())
    dF=[g.degree(x) for x in V]; cap=[min(D,D-6+dF[x]) for x in V]
    need=7*D-41+len(F)
    if sum(cap)<need: continue
    # enumerate n vectors: to limit, only minimal-ish: n monotone in effect? r increases with n, so larger n only helps.
    # So it suffices to check n vectors that are "minimal": sum exactly = need (since increasing any n_x only increases r's).
    def rec(i,rem,cur):
        global bad
        if i==7:
            if rem==0 and not ok(F,cur):
                bad+=1
                print("BAD",sorted(F),cur,flush=True)
            return
        lo=max(0,rem-sum(cap[i+1:])); hi=min(cap[i],rem)
        for v in range(lo,hi+1): rec(i+1,rem-v,cur+[v])
    rec(0,need,[])
print("bad",bad)
