from neutral import *

A=(7,6,0,1,0)
B=(8,1,6,1,1)
def span(f):d,u,m,s,k=f;return d+m+2*s+k,d+2*m+6*s
assert all(not any(lo<=p<=hi for p in TARGET) for lo,hi in map(span,(A,B)))
assert span(A)==(9,13) and span(B)==(17,26)
mask=contact(A,B)
assert [e for e in EDGES if mask&bit(e)]==[(U,Q)]
assert cap(A,mask)==1
old=bit((U,N))|bit((U,Q))|bit((U,L))
assert cap(A,old)==2
# A at centre, two B neighbours. The edge phenotype imposed by B is
# impossible twice, though the old colour-only cap of two allows it.
assert [bool(contact(A,B)&bit(e)) for e in EDGES].count(True)==1
assert reflected_mask(mask)==contact(B,A)==bit((U,L))
print("strict Hall separation: A=(7,6U,0M,1 short S), B=(8,1U,6M,1 long S)")
print("sole contact A UQ / B UL, lifted union interval [21,31]")
print("decorated A capacity 1 < undecorated A capacity 2")
# Closed-face multiset toy separation from the scalar S/long identity.
assert 2*(A[3]-3*A[4])+(B[3]-3*B[4])==0
w=(-1,0,0,0)
assert 2*maximum(A,w)+maximum(B,w)==-1
print("global example: 2 A + 1 B obeys the old scalar S/long identity but violates UQ/UL conservation")
