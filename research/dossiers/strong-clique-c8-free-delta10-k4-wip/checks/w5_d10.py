# W5 analog (e_out<=7) at Δ=10: sum n >= 33+|F|
# Δ=10 variant (native, Neon review pending): n_x<=6+dF, sum n >= 30+|F| (|C|>=50 with e(Q)<=10)
# Hand-reduction check for cell (5,2) with a 5-vertex Q (e_out in 8..10): for every F on 5 vertices and every n with
# 0<=n_x<=7+dF(x), sum(7+dF-n) <= |F|-2: either G[U] has a 2-path x-y-z with n_x,n_z>=3 (Lemma Q applies),
# or F has a 4-cycle on vertices with n>=6 (realizers >=4, C8).
import itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
bad=0; tot=0
cyc=[]
for L in range(3,6):
    for S in itertools.combinations(range(5),L):
        for p in itertools.permutations(S[1:]):
            if p[0]<p[-1]: cyc.append((S[0],)+p)
def sdr_cycle(F,n):
    for c in cyc:
        L=len(c); es=[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L])) for i in range(L)]
        fe=[e for e in es if e in F]
        if L+len(fe)!=8: continue
        r=sorted(max(0,min(n[a],n[b])-2) for a,b in fe)
        if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
for g in [g for g in graph_atlas_g() if g.number_of_nodes()==5]:
    F=set((min(a,b),max(a,b)) for a,b in g.edges()); d=[g.degree(x) for x in range(5)]
    cap=[6+d[x] for x in range(5)]; need=sum(cap)-(len(F)-3)
    G={x:[y for y in range(5) if y!=x and (min(x,y),max(x,y)) not in F] for x in range(5)}
    for n in itertools.product(*[range(c+1) for c in cap]):
        if sum(n)<need: continue
        tot+=1
        okQ=False and any(n[x]>=3 and n[z]>=3 for y in range(5) for x,z in itertools.combinations(G[y],2))
        okC4=any(all((min(c[i],c[(i+1)%4]),max(c[i],c[(i+1)%4])) in F for i in range(4)) and all(n[v]>=6 for v in c)
                 for S in itertools.combinations(range(5),4) for c in [(S[0],)+p for p in itertools.permutations(S[1:]) if p[0]<p[-1]])
        okS=sdr_cycle(F,n)
        if not (okQ or okC4 or okS): bad+=1; print('BAD',sorted(F),n)
print('checked',tot,'bad',bad)
