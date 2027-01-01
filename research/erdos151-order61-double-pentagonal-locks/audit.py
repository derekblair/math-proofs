from collections import Counter
from itertools import permutations, product
N=5
ALL=(1<<N)-1
V=range(N)
assign=range(ALL+1)
cycles=[(i,(i+1)%N) for i in V]
def bit(w,i): return (w>>i)&1
def W(col): return tuple(w for w in assign if all((bit(w,i),bit(w,j)) != (bit(col,e),)*2 for e,(i,j) in enumerate(cycles)))
def extended(ca,cb,p,A,B):
 for t,w,u in product(range(2),W(ca),W(cb)):
  if all(any(
   (bit(w,i),s)!=(bit(A,i),)*2 and (bit(u,p[i]),r)!=(bit(B,i),)*2 and
   (s,r)!=(t,t) for s,r in product(range(2),repeat=2)) for i in V): return True
 return False
def U(ca,cb,p,t):
 hist={sum((bit(w,i)==bit(u,p[i])==1-t)<<i for i in V) for w,u in product(W(ca),W(cb))}
 return {m for m in assign if all(m&hit for hit in hist)}
def central_vertex(col,q):
 return [i for i in V if bit(col,i)!=q and bit(col,(i-1)%N)!=q]
counts=Counter()
first=None
for ca in assign:
 for cb in range(ca,ALL+1):
  for p in permutations(V):
   counts['systems']+=1
   for m0,m1 in product(U(ca,cb,p,0),U(ca,cb,p,1)):
    if m0&m1:continue
    counts['bad pairs']+=1
    assert m0^m1==ALL
    A=B=m0
    q=1 if ca.bit_count()==2 else 0
    assert (ca.bit_count(),cb.bit_count())==((2,2) if q else (3,3))
    i=(m0 if q else m1).bit_length()-1
    assert (m0 if q else m1)==1<<i
    assert central_vertex(ca,q)==[i] and central_vertex(cb,q)==[p[i]]
    assert not extended(ca,cb,p,A,B)
    for e in V:
     assert extended(ca^(1<<e),cb,p,A,B)
     assert extended(ca,cb^(1<<e),p,A,B)
     assert extended(ca,cb,p,A^(1<<e),B)
     assert extended(ca,cb,p,A,B^(1<<e))
     counts['single-flip escapes']+=4
    if first is None:first=(ca,cb,p,m0,m1)
assert counts=={'systems':63360,'bad pairs':60,'single-flip escapes':1200}
print(dict(counts));print('first literal bad profile:',first)
