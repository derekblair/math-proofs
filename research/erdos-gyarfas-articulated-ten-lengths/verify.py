from cover4rings_pure import catalog,search
from itertools import product

def D(x): return x>=4 and x&(x-1)==0
def hit(S,j,k):
  q={0}
  for _ in range(k): q={x+y for x in q for y in S}
  return any(D(x+j) for x in q)

S0=[]
for a in range(2,9):
 S=tuple(range(a,a+5))
 if all(hit(S,j,1) for j in range(3)) and all(hit(S,j,3) for j in range(4)):
  S0.append(S)
assert S0==[tuple(range(a,a+5)) for a in (2,3,4)]
powers=tuple(1<<i for i in range(2,21))
out=set()
for P,Q,R,j in product(powers,powers,powers,(-1,1,3)):
  g=(R-2-P)//2
  if abs(g)%2==1 and 2*Q-2-2*P==2*j*g:
    assert abs(g)==1
    out.add((P,Q,R,j))
assert out
print('finite controls on progression relation:',len(out),'triples and relative indices')
for S,count,nodes in zip(S0,[13,25,48],[10,17,29]):
 assert len(catalog(S))==count
 r=search(S,gap_sets=(tuple(range(S[-1])),))
 assert r==(False,nodes)
 print(S,'items',count,'nodes',nodes,'survives',r[0])
