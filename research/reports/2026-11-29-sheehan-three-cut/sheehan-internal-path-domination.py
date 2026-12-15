from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import permutations
P=SourceFileLoader('s',str(Path(__file__).with_name('sheehan-red-stable-green-domination.py'))).load_module()
Q=(0,2,4,1,6,3,5,7)
def can_hit(A):
 V=range(len(A))
 stable=[s for s in range(1<<len(A)) if not s&(s<<1)]
 masks=[sum(1<<j for j in A[i:i+3]) for i in range(len(A)-2)]
 return any(all(s&m for m in masks) for s in stable)
assert not can_hit(Q)
possible=0
for n in range(1,8):
 for A in permutations(range(n)):
  if n>1 and A[0]>A[-1]:continue
  if any(abs(x-y)==1 for x,y in zip(A,A[1:])):continue
  possible+=1
  assert can_hit(A)
def check(n,R,F,H=None):
 r=P.cyc(R);g=frozenset().union(*(P.cyc(A) for A in F))
 assert len(g)==len(r)==n and not r&g
 assert set().union(*map(set,F))==set(R)
 if H is not None:
  h=P.cyc(H);assert len(h)==n and h!=r and h<=r|g
 if len(F)==2:
  assert all(len(A)%2 for A in F)
  assert sum((x in F[0])!=(y in F[0]) for x,y in r)>=4
 if n<=18:
  conv={a:i for i,a in enumerate(R)}
  assert not P.select(n,[(conv[a],conv[b]) for a,b in g])
for n in range(12,157):
 d=n-8;fresh=list(range(8,n));r=tuple(range(n))
 z=list(range(1,d,2))+(list(range(0,d,2)) if d%2==0 else [0]+list(range(4,d,2))+[2])
 G=Q+tuple(fresh[i] for i in z)
 check(n,r,[G])
for n,fs,i,j in [
 (8,((6,4,2),(5,7,1,3,0)),1,3),
 (10,((3,6,1),(7,5,9,4,2,8,0)),1,3),
 (12,((4,0,10,3,6),(2,11,8,5,1,9,7)),0,4)]:
 r=list(range(n));h=r[:i+1]+r[i+1:j+1][::-1]+r[j+1:]
 check(n,r,fs,h)
for n in range(14,158,2):
 m=n-9;a=8;b=list(range(9,n));r=list(range(8))+[b[0],a]+b[1:]
 g=Q+(a,);f=tuple(b[2*i%m] for i in range(m))
 h=r.copy();h[3],h[4]=h[4],h[3]
 check(n,r,[g,f],h)
print(possible,'all smaller edge-disjoint red/green path pairs feasible; P8 impossible; 145 both-Hamilton and 75 even odd-factor prefixes verified')
