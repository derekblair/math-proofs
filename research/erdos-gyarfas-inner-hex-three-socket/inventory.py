from collections import defaultdict
from pathlib import Path
from arcs import cases,D
P=[q for m in range(3,26) for q in cases(m)]
assert P==[tuple(map(int,l.split())) for l in Path('CASES25.txt').read_text().splitlines()]
assert P[0]==(11,4,4,3) and len([q for q in P if q[0]==11])==1
expected={(n,f,*q) for n in range(11,26,2) for f in (0,1) for q in P if q[0]<=n}
seen=set();S=defaultdict(lambda:[0]*6)
for L in Path('EXPECTED.log').read_text().splitlines():
 if L.startswith('section '):continue
 a,*x=L.split();assert a=='row' and x[7]=='visits/leaves/surv/short/sector'
 n,f,c,m,a,b,d=map(int,x[:7]);assert c==0
 k=(n,f,m,a,b,d)
 assert k in expected and k not in seen;seen.add(k)
 A=list(map(int,x[8:]));assert A[2]==0
 for i,b in enumerate((1,*A)):S[n][i]+=b
assert len(seen)==906 and seen==expected
print('perimeters',[(m,len(list(cases(m)))) for m in sorted({q[0] for q in P})])
for n,V in sorted(S.items()):print(n,'rows/visits/leaves/residual/short/sector',*V)
