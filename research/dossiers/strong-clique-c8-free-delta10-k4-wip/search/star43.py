# Lemma STAR check (native, Neon review pending). F = {12,13,23}: G[U] = star, centre 0, leaves 1,2,3.
# Proven facts used (PROOF §O): (c) no edge p-q, p in Z = N_out(0), q in L = U_x N_out(x), p != q;
#  hence every C[Q] edge has an end in R = O - Z - L (classes Z-L, L-Z, P = Z∩L independent in C[Q]);
#  b in R with a C[Q]-nbr in L-Z is adjacent to all of Z0 = N^C_out(0) (|Z0| = n_0);
#  b in R with a C[Q]-nbr in Z-L is adjacent to all of L0 = U N^C_out(x) (|L0| >= max leaf n);
#  ab in C[Q], a,b in R: N(a) ∪ N(b) ⊇ Z0 ∪ L0, |Z0 ∪ L0| >= n_0 + |L0| - pmax.
# Vertices of Q labelled R are outside Z0 ∪ L0; deg <= 10.
import json, itertools, sys
sys.argv=['x','0','0']; exec(open('qfilter43b.py').read().split("BV={e:")[0])
QD={n:(q,cq) for n,q,cq in Qs}
def pbound(m):
    # P ⊆ N_out(x) - N_out(y) - N_out(z) for one leaf x, or |P| <= 1; |N_out(x)| <= 9, |N_out(x)∩N_out(y)| >= min-2
    c=lambda x,y: max(0,min(m[x],m[y])-2)
    return max(1,max(9-max(c(x,y),c(x,z)) for x,y,z in [(1,2,3),(2,1,3),(3,1,2)]))
def ok_label(q,cq,lab,m):
    n0=m[0]; L0=max(m[1:]); pm=pbound(m)
    adj={v:set() for v in range(q)}
    for a,b in cq: adj[a].add(b); adj[b].add(a)
    if sum(1 for v in lab if v=='P')>pm: return False
    for a,b in cq:
        if lab[a]!='R' and lab[b]!='R': return False
    need={}; nP=sum(1 for v in lab if v=='P')
    for b in range(q):
        if lab[b]!='R': continue
        nR=sum(1 for v in adj[b] if lab[v]=='R')
        hasL=any(lab[v]=='L' for v in adj[b]); hasZ=any(lab[v]=='Z' for v in adj[b])
        if hasL and hasZ: req=n0+L0-pm
        elif hasL: req=n0
        elif hasZ: req=L0
        else: req=0
        # >= 2 P-vertices: all private to one leaf x (STAR-d); an R-nbr b of p in P dominates N^C(y) ∪ N^C(z), y,z != x,
        # which is disjoint from Z0 (Z0 ∩ L ⊆ P ⊆ N(x) only) and has size >= second-largest leaf value.
        if nP>=2 and any(lab[v]=='P' for v in adj[b]):
            L2=sorted(m[1:])[1]
            if hasL: req=max(req,n0+L2)
            req=max(req,L2)
        # nbrs of b labelled R are not in Z0 ∪ L0; nbrs labelled L may lie in L0, Z in Z0 (count them only if they can't)
        extra=nR
        if hasL and not hasZ and req==n0: extra+=sum(1 for v in adj[b] if lab[v] in 'L')  # L-Z vertices are not in Z0 (only when req counts Z0 alone)
        if hasZ and not hasL: extra+=sum(1 for v in adj[b] if lab[v] in 'Z')  # Z-L vertices are not in L0
        if req+extra>10: return False
        need[b]=(req,extra)
    for a,b in cq:
        if lab[a]=='R' and lab[b]=='R':
            # N(a) ∪ N(b) ⊇ Z0 ∪ L0 (outside Q-R part); a's R-nbrs and b's R-nbrs are outside Z0∪L0
            ca=10-sum(1 for v in adj[a] if lab[v]=='R'); cb=10-sum(1 for v in adj[b] if lab[v]=='R')
            if ca+cb < n0+L0-pm: return False
    # demand counting: t in Z0 must be adjacent to an R-end of every C[Q] edge with no end in Z∪P (L-R edges force the R end);
    # t in L0 - Z0 likewise for edges with no end in L∪P. Pairs (t,b), b in R_Q: per b at most 10 - deg_{C[Q][R]}(b).
    R=[v for v in range(q) if lab[v]=='R']
    def tau(bad):
        E=[(a,b) for a,b in cq if lab[a] not in bad and lab[b] not in bad]
        forced=set(); free=[]
        for a,b in E:
            if lab[a]!='R': forced.add(b)
            elif lab[b]!='R': forced.add(a)
            else: free.append((a,b))
        best=None
        for k in range(len(R)+1):
            for S in itertools.combinations(R,k):
                S=set(S)|forced
                if all(a in S or b in S for a,b in free):
                    if best is None or len(S)<best: best=len(S)
            if best is not None and best<=k: break
        return best
    tZ=tau('ZP'); tL=tau('LP')
    # path-pair rule (outside t in W): t,t' in Z0∩W (both ~0): no b in N(t), b' in N(t'), b != b', joined by a 5-vertex
    # C[Q]-path (0 t b..b' t' 0 = C8); same for t,t' in N^C(x)∩W, one leaf x; t in Z0∩W, t' in N^C(x)∩W: 4-vertex path
    # (0 t b..b' t' x 0). N_R(t) contains a cover set from covs(...).
    def covs(bad):
        E=[(a,b) for a,b in cq if lab[a] not in bad and lab[b] not in bad]
        forced=set(); free=[]
        for a,b in E:
            if lab[a]!='R': forced.add(b)
            elif lab[b]!='R': forced.add(a)
            else: free.append((a,b))
        out=[]
        for k in range(len(R)+1):
            for S in itertools.combinations(R,k):
                S=frozenset(S)|forced
                if all(a in S or b in S for a,b in free) and not any(T<=S for T in out): out.append(S)
        return out
    def compat(S,T,P):
        return not any(b!=c and frozenset((b,c)) in P for b in S for c in T)
    nZW=n0-sum(1 for v in lab if v in 'ZP')
    nLW=L0-sum(1 for v in lab if v in 'LP')
    CZ=covs('ZP'); CL=covs('LP')
    PL=[v for v in range(q) if lab[v]=='P']
    # two P vertices lie in one P_x (Lemma STAR-d): both ~0 and ~x: 0 p..p' 0 (7-path), 0 p..p' x 0 (6-path)
    for p,p2 in itertools.combinations(PL,2):
        if frozenset((p,p2)) in P6 or frozenset((p,p2)) in P7: return False
    # p in P, t in Z0∩W, b in N_R(t): 0 t b..p 0 is a C8 if b..p is a 6-vertex path
    if nZW>=1 and PL and not any(all(not any(frozenset((b,p)) in P6 for b in S) for p in PL) for S in CZ): return False
    if nZW>=2 and not any(compat(S,T,P5) for S in CZ for T in CZ): return False
    if nLW>=2 and not any(compat(S,T,P5) for S in CL for T in CL): return False
    if nZW>=1 and nLW>=1 and max(nZW,nLW)>=2 and not any(compat(S,T,P4) for S in CZ for T in CL): return False
    cap=sum(10-sum(1 for v in adj[b] if lab[v]=='R') for b in R)
    if n0*tZ+max(0,L0-pm)*tL>cap: return False
    return True
def closes(q,cq,m):
    global P4,P5,P6,P7
    g=nx.Graph(); g.add_nodes_from(range(q)); g.add_edges_from(cq); P4=paths_k(g,4); P5=paths_k(g,5); P6=paths_k(g,6); P7=paths_k(g,7) if q>=7 else set()
    for lab in itertools.product('ZLPR',repeat=q):
        if ok_label(q,cq,lab,m): return lab
    return None
r=json.load(open('ext43.json'))
tot=0; cl=0; left=[]
for name,F,_,bad in r:
    if not bad or F!=[[1,2],[1,3],[2,3]]: continue
    q,cq=QD[name]
    for m in bad:
        assert min(m[1:])>=6 and m[0]>=1 and max(m[1:])<=9 and m[0]<=7  # SL commons >= 4 for (c),(d); caps
        tot+=1; w=closes(q,cq,m)
        if w is None: cl+=1
        else: left.append((name,m,''.join(w)))
print('star vectors',tot,'closed',cl); print(left[:10])
