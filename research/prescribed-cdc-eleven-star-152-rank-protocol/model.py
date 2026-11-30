"""Exact single-model rank protocol. This is NOT a forall-model search."""
from functools import cache
from itertools import combinations, product
import json,sys
from shaft import step,START

K5=list(combinations(range(5),2))
H=(1,2,3); B=(0,1)
Z=(0,)*8
@cache
def evaluate(w):
    s=START
    for c in w: s=step(s,int(c))
    return s

@cache
def put(X,v):
    for i in range(7,-1,-1):
        if (v>>i)&1 and X[i]:v^=X[i]
    if not v:return X
    p=v.bit_length()-1
    return tuple(v if i==p else x^v if (x>>p)&1 else x for i,x in enumerate(X))

def add(X,Y):
    for j in Y:
        if j:X=put(X,j)
    return X

@cache
def xorset(X,Y):
    return sum(1<<v for v in {a^b for a,b in product(range(4),repeat=2)
                            if (X>>a)&1 and (Y>>b)&1})

def solve(M):
    # Leaves 0..9 are the lexicographic K5 signatures, leaf 10 is the rare-pair control.
    E={}
    for u,v,w in M["edges"]:
        assert set(w)<=set("01") and u!=v and v not in E.get(u,{})
        E.setdefault(u,{})[v]=w
        E.setdefault(v,{})[u]=w[::-1]
    assert set(E)==set(range(20))
    assert all(len(E[i])==(1 if i<=10 else 3) for i in E)
    assert sum(map(len,E.values()))==38
    typ=M["rare_control"]
    assert typ in ("literal","rare_minor","rare_major")
    def rarecut(s):return 1+int(typ!="literal" and s==int(typ=="rare_minor"))
    def cut(u,p):
        if u<10:return (0,2)
        own=(rarecut(0),rarecut(1)) if u==10 else (0,0)
        X=list(own)
        for v,w in E[u].items():
            if v==p:continue
            D=evaluate(w)[1];Y=cut(v,u)
            for s in B:X[s]=min(4,X[s]+min(D[2*s+t]+Y[t] for t in B))
        return tuple(X)

    # A local table is an exact mapping from RREF tag spans to possible rare XORs.
    # Every proper leaf stem hue is tried. No comparison between incomparable spans.
    def branch(u,p):
        F=[{} for _ in range(4)]
        if u<10:
            a,b=K5[u]
            for c in H:
                F[c][put(Z,((c<<(2*a))^(c<<(2*b)))&255)]=1
            return F
        kids=[(v,w) for v,w in E[u].items() if v!=p]
        assert len(kids)==2
        X,Y=[edge(v,u,w) for v,w in kids]
        for c in H:
            a,b=[d for d in H if d!=c]
            for t,s in ((a,b),(b,a)):
                for U,Mu in X[t].items():
                    for V,Mv in Y[s].items():
                        J=add(U,V)
                        F[c][J]=F[c].get(J,0)|xorset(Mu,Mv)
        return F
    def edge(u,p,w):
        A=evaluate(w)[0];F=[{} for _ in range(4)]
        X=branch(u,p)
        for s,t in product(H,repeat=2):
            Q=A[3*(s-1)+(t-1)]
            if not Q:continue
            for L,C in X[t].items():
                F[s][L]=F[s].get(L,0)|xorset(C,Q)
        return F
    q,w=next(iter(E[10].items()))
    probe=edge(q,10,w)[1]  # Rare twig stem is 1, wlog by a common palette permutation.
    choices={"literal":12,"rare_minor":14,"rare_major":13}[typ]
    robust=min(cut(10,-1))>=4
    good=any(all(X) and (M&choices) for X,M in probe.items())
    return {"robust":robust,"full_rank_with_zero_rare":good,"root_spans":len(probe)}

if __name__=="__main__":
    print(json.dumps(solve(json.load(open(sys.argv[1]))),sort_keys=True))
