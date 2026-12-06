# generalised to |U|=u (argv[3])
# Cells (6,0)/(6,1) at Δ=D (native, Neon review pending): F on 6 vertices, n_x <= D-5+dF(x),
# sum n >= 7(D-3)+1 - (15-|F|) - eout. Check for a weight-8 cycle in K_U with SDR (r = min(n)-2). Prints bad (F,n).
import itertools, sys
from networkx.generators.atlas import graph_atlas_g
D=int(sys.argv[1]); eout=int(sys.argv[2]); u=int(sys.argv[3])
cyc=[]
for L in range(3,u+1):
    for S in itertools.combinations(range(u),L):
        for p in itertools.permutations(S[1:]):
            if p[0]<p[-1]: cyc.append((S[0],)+p)
def ok(F,n):
    for c in cyc:
        L=len(c); es=[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L])) for i in range(L)]
        fe=[e for e in es if e in F]
        if L+len(fe)!=8: continue
        r=sorted(max(0,min(n[a],n[b])-2) for a,b in fe)
        if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
bad=0; badF=set()
for gi,g in enumerate(graph_atlas_g()):
    if g.number_of_nodes()!=u: continue
    F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in range(u)]
    cap=[min(D,D-(u-1)+dF[x]) for x in range(u)]
    need=7*(D-3)+1-(u*(u-1)//2-len(F))-eout
    if sum(cap)<need: continue
    def rec(i,rem,cur):
        global bad
        if i==u:
            if rem==0 and not ok(F,cur): bad+=1; badF.add(gi); print('BAD',gi,sorted(F),cur,flush=True)
            return
        lo=max(0,rem-sum(cap[i+1:])); hi=min(cap[i],rem)
        for v in range(lo,hi+1): rec(i+1,rem-v,cur+[v])
    rec(0,max(need,0),[])
print('bad',bad,'F-classes',sorted(badF))
