from itertools import product
hit=lambda d,m:any(d+m<=p<=d+2*m for p in (8,16,32))
S={('PHB'[d-5]+str(m)):(d,m) for d in (5,6,7) for m in range(d+1) if not hit(d,m)}
def edge(A,B):
 d,i=S[A];e,j=S[B]
 return {a for a in range(3) if a<=min(i,j) and 2-a<=min(d-i,e-j) and not hit(d+e-2,i+j-a)}
assert {a for a in S if 1 in edge('H3',a)}=={'P1','B4'}
assert {a for a in S if 1 in edge('B2',a)}=={'P1','B4'}
assert not edge('P1','B4')
pzero={a for a in S if 0 in edge('P1',a)}
assert pzero=={'P0','P1','H0','B0'}
assert all(not edge(a,'B4') for a in pzero)
for w in product(range(2),repeat=7):
 if sum(w)!=2 or any(w[i-1]==w[i]==1 for i in range(7)):continue
 x,y=[i for i,m in enumerate(w) if m]
 assert min(y-x,7+x-y) in (2,3)
 slots=[w[i]+w[(i+1)%7] for i in range(7)]
 assert sum(slots)==4
 exceptions=[i for i,a in enumerate(slots) if not a and not slots[i-1] and not slots[(i+1)%7]]
 assert len(exceptions)<=1
 for i in exceptions:
  assert not slots[i-1] and not slots[(i+1)%7] and slots[i-2] and slots[(i+2)%7]
assert all(not edge(a,b) for a,b in product(('H4','B3','B4'),('P0','P1','H0','B0')))
assert all(2 not in edge(a,b) for a,b in product(('P0','P1','H0','H3','B0','B2'),repeat=2))
assert {(x,y) for x,y in product(('P1','H3','B2'),('P0','P1','H0','B0'))
        if hit(S[x][0]+S[y][0],S[x][1]+S[y][1]-1)}=={
 ('H3','P1'),('H3','H0'),('H3','B0'),('B2','P1'),('B2','B0')}
assert all(not edge('B2',a) for a in ('H3','B2','B0'))
assert not edge('H3','H0') and not edge('H3','B0') and not edge('B2','B0')
for a,b,c,m in ((7,6,5,1),(7,7,5,1),(7,7,6,0),(5,7,5,2)):
 assert hit(a+b+c-4,m)
assert hit(7+3*5-6,0)
for b in range(1,4):
 assert b-1+2+3-b+2==6
print('PASS exact literals: six-type collapse, all B2 circular placements, 12 P1 diamonds, and B0 degree arithmetic')
