"""Two prescribed triangles on a connected complement; fixed mixed-coset control."""
from itertools import combinations,product
from collections import Counter
from exact import certify,prep,cycle_basis

# Replace vertices 0 and 1 of K3,3 by triangles. Other vertices keep
# IDs 0=old2, 1=old3, 2=old4, 3=old5. Triangles use 4..6 and 7..9.
E=[(x,4+x-1)for x in (1,2,3)]+[(x,7+x-1)for x in (1,2,3)]+[(0,x)for x in (1,2,3)]
E+=list(combinations(range(4,7),2))+list(combinations(range(7,10),2))
S=set(range(9,15))
pH=[1+(j+i)%3 for i in range(3) for j in range(3)]
assert len(list(cycle_basis(E[:9])))==0  # nine H edges, ten vertices, connected by the star gadget
A=Counter()
for v,w in product(range(8),repeat=2):
    c0,c1,c2=pH[:3];d0,d1,d2=pH[3:6]
    p=pH+[v,v^c0,v^c1,w,w^d0,w^d1]
    if not all(p):continue
    U=bool(v&4);V=bool(w&4)
    t,_=certify(E,S,p)
    assert (t is not None)==(U==V)
    a={i:4*int(U)for i in range(4,7)}|{i:4*int(V)for i in range(7,10)}
    q,_=certify(E,S,p,a);assert q is not None
    # Despite arbitrary use of other third coordinates, these chosen
    # anchor labels give one P coset on H, hence at most five labels.
    _,inc,_,_,_=prep(E,S,p)
    L=[]
    for e,(r,s) in enumerate(E):
        d=q[r]^p[next(j for j in inc[r]if j!=e)]
        L.append({d,d^p[e]})
    assert all(L[e]<={0,1,2,3}for e in range(9))
    assert len(set().union(*L))<=5
    A[U==V]+=1
    if U!=V and A[False]==1:
        print('Mixed-coset control flow:',p)
        print('Two-label translations:',q,'component labels',a[4],a[7])
print('All rank-two H flow extensions:',dict(A),'same coset=True')
