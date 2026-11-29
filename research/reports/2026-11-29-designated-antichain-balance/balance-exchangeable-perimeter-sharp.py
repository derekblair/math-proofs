from itertools import combinations
W10=[(0,1,1),(0,2,1),(1,2,2),(1,3,1),(2,3,1),(2,4,3),(3,4,3),(3,5,1),
     (4,5,5),(4,6,1),(5,6,3),(5,7,3),(6,7,1),(6,8,1),(7,8,2),(7,9,1),(8,9,1)]
W7=[(0,2,2),(1,2,1),(1,3,2),(2,3,4),(3,4,6),(4,5,4),(5,6,2)]
M9=[(0,1,4,5,8),(0,1,5,6,14),(0,1,6,7,12),(0,1,7,8,6),(0,2,7,8,13),
    (0,6,4,5,5),(1,2,6,8,13),(1,2,7,8,2),(1,6,4,5,1),(2,3,6,7,3),
    (2,3,7,8,11),(3,4,2,7,1),(3,4,2,8,5),(3,4,7,8,8),(4,5,2,3,7),(5,6,3,4,7)]
def s(A,B,i,j):
  lev=lambda x: 0 if x in A else 2 if x in B else 1
  a,b=lev(i),lev(j)
  return 1 if a<b or (a==b and a!=1) else -1 if a>b else 0
def cert(k,l,r,W):
  assert all(0<=i<j<k and a>=0 for i,j,a in W)
  S=[sum(a*s(A,B,i,j) for i,j,a in W)
     for A in combinations(range(k),l)
     for B in combinations([x for x in range(k) if x not in A],r)]
  return len(S),max(S),sum(a for _,_,a in W)
assert cert(10,2,2,W10)==(1260,10,31)
assert cert(7,2,1,W7)==(105,7,21)
assert sum(w for *_,w in M9)==116 and all(a<b and c<d and len({a,b,c,d})==4 and w>0 for a,b,c,d,w in M9)
assert min(sum(w*s((a,b),(c,d),i,j) for a,b,c,d,w in M9) for i,j in combinations(range(9),2))==42
for l in range(1,9):
  h=2*l-2
  W=[(i,h,1) for i in range(h)]+[(h,h+1,l),(h+1,h+2,2)]
  _,v,tot=cert(2*l+1,l,0,W)
  assert v==l and tot==3*l
print('1260 two-plus-two and 105 two-plus-one exact scores; 16-pattern nine-label obstruction; one-side witnesses through l=8')
