from itertools import combinations
from residual import PG,OFF
from plan import geometry

def norm(v):
    a=next(x for x in v if x)
    return tuple(a*x%3 for x in v)
def permutations():
    # Elementary transformations on dual line normals, with contragredient on points.
    f=(
      (lambda a,b,c:(b,c,a),lambda a,b,c:(b,c,a)),
      (lambda a,b,c:(b,a,c),lambda a,b,c:(b,a,c)),
      (lambda a,b,c:((a+b)%3,b,c),lambda a,b,c:(a,(b-a)%3,c)),
      (lambda a,b,c:((-a)%3,b,c),lambda a,b,c:((-a)%3,b,c))
    )
    ans=[]
    for dl,dp in f:
        g=[PG.index(norm(dl(*q))) for q in PG]
        h=[PG.index(norm(dp(*q))) for q in PG]
        assert set(g)==set(h)==set(range(13))
        assert all({h[c] for c in OFF[l]}==OFF[g[l]] for l in range(13))
        ans.append((g,h))
    return ans

def classes():
    P=permutations()
    S=set(combinations(range(13),6)); out=[]
    while S:
        m=min(S);stack=[m];S.remove(m);orb={m}
        for n in stack:
            for g,h in P:
                p=tuple(sorted(g[l] for l in n))
                if p not in orb:S.remove(p);orb.add(p);stack.append(p)
        out.append((m,orb))
    return out

if __name__=="__main__":
    for s,orb in classes():
        p,t,f,l,a,steps,z,C=geometry(s)
        print(s,len(orb),p,t,f,l,a,steps,C[a])
