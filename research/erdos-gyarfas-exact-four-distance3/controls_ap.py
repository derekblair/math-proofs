from itertools import combinations, product
from quartet import deficit_matrices,fits
from cover4fast import search,catalog
P=list(combinations(range(4),2))
bounds=0
for delta in combinations(range(1,11),3):
    if len({x%2 for x in (0,*delta)})<2:continue
    want=set()
    for Q in product((0,*delta),repeat=6):
        A=dict(zip(P,Q))
        if all(A[i,k]>=A[i,j]+A[j,k]+2 and (A[i,k]-A[i,j]-A[j,k])%2==0
               for i,j,k in combinations(range(4),3)):want.add(Q)
    assert set(deficit_matrices(delta))==want
    bounds+=1
print('Exact rank-matrix control:',bounds,'deficit universes')
c=0
for stem in range(5):
 for arm in product(range(4),repeat=4):
  for split in ((0,1),(0,2),(0,3)):
   d={(a,b):arm[a]+arm[b]+(stem if ((a in split)!=(b in split)) else 0) for a,b in P}
   A=fits(d)
   assert (arm,stem,split if stem else ()) in A
   assert all(all(x[a]+x[b]+(t if ((a in z)!=(b in z)) else 0)==d[a,b] for a,b in P) for x,t,z in A)
   c+=1
print('Exact quartet reconstruction:',c,'literal tree metrics including zero arms or stem')
S=(4,6)
assert [(it.V,it.W) for it in catalog(S) if it.V==(0,3,6) and it.W==(2,1,2)]==[((0,3,6),(2,1,2))]
assert search(S,controls=True,required=(0,3,6))[0]
print('Positive weighted partial-cover control')
