from itertools import combinations, product

def hits(d,m,z):return d+m<=z<=d+2*m
for f,sz,cc,min_m,max_m in [('P5',19,7,7,10),('H3',17,5,8,12)]:
 assert all(hits(sz,m,32) for m in range(min_m,max_m+1))
assert 5+4*7-2*(4+3)==19 and 21-8-6==7 and 21-8-3==10
assert 6+3*7-2*(3+2)==17 and 15-3-4==8 and 15-3==12

def e(u,v,n,d):
 return min((u-v)%n,(v-u)%n)<=d
# Every chord of a C5 creates a triangle with the two-edge path between its ends.
for u,v in combinations(range(5),2):
 if not e(u,v,5,1):
  assert any(e(u,w,5,1) and e(w,v,5,1) for w in range(5) if w not in (u,v))
# Complete triangle inventory of C6^2, and impossibility of six outside faces.
T=[frozenset(q) for q in combinations(range(6),3) if all(e(a,b,6,2) for a,b in combinations(q,2))]
triples=[frozenset((i,(i+1)%6,(i+2)%6)) for i in range(6)]
assert set(T)==set(triples+[frozenset((0,2,4)),frozenset((1,3,5))])
for Q in combinations(T,6):
 assert any(sum({i,(i+1)%6}<=q for q in Q)!=1 for i in range(6))
valid=[]
for a in product((0,1),repeat=6):
 if all(a[i-1]+a[i]==1 for i in range(6)):
  assert sum(a)==3
  valid.append(a)
assert len(valid)==2
assert 6+6+6==3*7-3
print('PASS 7 exact lift intervals, C5 chord test, complete 8-triangle saturated ring inventory')
