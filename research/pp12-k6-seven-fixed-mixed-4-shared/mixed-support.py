"""Independent binary-cyclic-run normalization of every mixed support."""
from itertools import combinations

E=list(combinations(range(6),2))
def cycle(m):
    N={x:[] for x in range(6)}
    for i,(u,v) in enumerate(E):
        if m>>i&1:N[u].append(v);N[v].append(u)
    L=[0]
    while (M:=sorted(set(N[L[-1]])-set(L))):
        L.append(M[0])
    assert len(L)==6 and 0 in N[L[-1]]
    return L
C=cycle(1880)
def support(U):
    W=set(U)
    return sum(1<<j for j,(u,v) in enumerate(E)if (u in W)==(v in W))
rows={}
for U in combinations(range(6),3):
    if 0 not in U:continue
    m=support(U)
    orbit={support(tuple(C[(sign*C.index(u)+off)%6]for u in U))
           for sign in (-1,1)for off in range(6)}
    root=min(orbit);shared=(1880&m).bit_count()
    # Each consecutive pair either crosses the triangle cut (even count) or lies in both supports.
    cross=sum((C[j] in U)!=(C[(j+1)%6] in U)for j in range(6))
    assert shared+cross==6 and cross in (2,4,6)
    if root not in rows:rows[root]=shared,orbit
    else:assert rows[root]==(shared,orbit)
assert {k:(c,len(r))for k,(c,r)in rows.items()}=={5905:(4,3),6354:(2,6),28707:(0,1)}
for m,(c,orb) in sorted(rows.items()):
    print(m,'shared edges',c,'literal support orbit',len(orb),'dihedral stabilizer',12//len(orb))
