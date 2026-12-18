from fractions import Fraction as F
from pathlib import Path
import json,re
p=Path('budget.js').read_text()
ranges=json.loads(re.search(r'const spans=(\[\[.*\]\]);',p).group(1))
S=10**7
M=F(20011090,S)
L=F(4711100,S)
A=F(4759000,S)
def W(*v):
    c,b,a=sorted(v)
    if not c or a*b>=c*(a+b):
        return a+b
    return (a*b+c*(a+b))**2/(4*a*b*c)
z=F(1)
worst=[z+F(17,8)*L,W(z,z,z-A),0,0,0,0,0,0]
checks=0
for start,end,T,U in ranges:
    T,U=F(T,S),F(U,S)
    for k in range(start,end,100):
        r0,r1=F(k,S),F(k+100,S)
        B=z-r0;D=B-T;a=2*A-U;x0=z-D
        assert 0<=U<=A and 0<=x0<=2*A and x0<=2*a
        weak=z-r1+W(r1+T,r1,r1)
        hi=D+W(x0,2*a,a)
        crossover=max(F(0),min(U,2*A-B))
        low1=D+min(B,2*A-crossover)+W(2*crossover,A,A)
        low2=D+min(B,2*A-U)+W(2*U,A,A)
        now=[z+A,D+2*A,weak,hi,low1,low2]
        worst[2:]=[max(v,w) for v,w in zip(worst[2:],now)]
        assert all(x<=M for x in now)
        for k in (F(0),U*crossover/(1+U),crossover==0 and U/3 or (crossover+U)/2,U):
            assert D+min(B,2*A-k)+W(2*k,A,A)<=max(low1,low2)
        for y in (F(0),x0/2,x0,(x0+2*A)/2,2*A):
            assert min(D,z-y)+W(y,2*a,a)<=hi
        checks+=1
assert checks==479 and all(x<=M for x in worst)
print(json.dumps({"boxes":checks,"worst_exact":[str(x) for x in worst],"limit":str(M)}))
