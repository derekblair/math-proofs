from itertools import combinations, permutations, product
def group(S):
    E={p for p in combinations(range(9),2) if S[p[0]]>>p[1]&1}
    groups=[tuple(u for u,m in enumerate(S) if m.bit_count()==d) for d in sorted({m.bit_count() for m in S})]
    L=[]
    for g in product(*(permutations(t) for t in groups)):
        P=dict((u,v) for t,p in zip(groups,g) for u,v in zip(t,p))
        if {tuple(sorted((P[u],P[v]))) for u,v in E}==E:L.append(P)
    return L

