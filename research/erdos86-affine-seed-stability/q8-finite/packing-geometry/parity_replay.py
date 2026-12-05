from collections import Counter
from itertools import combinations,product
for budget,rich in ((35,16),(41,18)):
 vals=[]
 for a,b,c in product(range(11),range(31),range(budget+1)):
  if a+b+c<=budget and b-c<=20 and (b+a)%2==0:
   vals.append((3*a+2*b+c,a,b,c))
 v=max(vals)
 assert v[0] < 5*rich
 print(budget,'squares, max aggregate from top parity inequalities:',v)
D=list(combinations(range(5),2))
ids=lambda h:[i for i in range(5) if i not in h]
S=[tuple(zip(ids(T),bits)) for T in D for bits in product((0,1),repeat=3)]
C=[((i,a),(j,b)) for i,j in D for a,b in product((0,1),repeat=2) if a!=b]
assert len(C)==20
m=lambda q:sum(x==0 for _,x in q)
for c in C:
 assert Counter(m(s) for s in S if set(c)<=set(s))=={1:3,2:3}
for s in S:
 if m(s) in (1,2):assert sum(set(c)<=set(s) for c in C)==2
print('literal Q5 states:',len(S),'three-faces with one preferred bit:',len(C))
