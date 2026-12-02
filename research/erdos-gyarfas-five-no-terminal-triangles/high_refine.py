from sys import stdin,stderr
from peel_spectra import D
from cap5 import cap,matrices
from gap_union5 import cut

R=[tuple(map(int,r.split())) for r in stdin]
A=[S for S in R if sum((S[-1]-v)%2==0 for v in S[:-1])>=2 and any(x in D and (x-1 in S or x+1 in S) for x in S)]
B=[S for S in A if S[-1]+1<=cap(S)]
C=[S for S in B if S[-1]+1<=cut(S)]
assert len(C)==1597
print('cheap, graph-paired dyadic/e≥2, contact, grouped contacts:',len(R),len(A),len(B),len(C),file=stderr)
print('five-rank matrices in final profiles:',sum(bool(matrices(tuple(sorted(S[-1]-x for x in S)),5)) for S in C),file=stderr)
for S in C:print(*S)
