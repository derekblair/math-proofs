from itertools import product
from collections import Counter
# h1 saves four with a short zero, h3 or h4 saves one.
z1=[0,4,2,3,1]
P={}
P={}
for sizes in [(16,16,16),(16,16,22),(16,22,22),(22,22,22)]:
    def pp(i,j):
        p,q=sizes[i],sizes[j]
        return (6,8,10,12,16) if p==q==16 else range(17,23) if p==q==22 else range(11,17)
    hs=set()
    for ab,ac,bc in product(pp(0,1),pp(0,2),pp(1,2)):
        for t in range(23):
            V=(t,ab-t,ac-t,bc-t,sizes[0]-ab-ac+t,sizes[1]-ab-bc+t,sizes[2]-ac-bc+t)
            n=(32-(sum(sizes)-(ab+ac+bc)+t),sum(V[4:]),sum(V[1:4]),V[0])
            if min(V)<0 or min(n)<0 or n[0]<5:continue
            hs.add(n)
    out=set()
    for n in sorted(hs):
        for e in product(*(range(i+1) for i in n)):
            if sum(e) not in (12,18,21,24) or 32-n[0]+e[0]>27:continue
            h=[0]*5
            for i in range(4):h[i]+=n[i]-e[i];h[i+1]+=e[i]
            z=min(15,h[1]);v=min(15-z,h[3]+h[4]);count=sum(a*b for a,b in zip(z1,h))-4*z-v
            if count<=12:out.add((n,e))
    P[sizes]=out
    P[sizes]=out
    print(sizes,len(out),sorted(set(sum(e) for n,e in out)))

for n,e in P[16,16,16]:
 assert n==(16,0,0,16) or (sum(e)==12 and e[3]>=11)
for n,e in P[16,16,22]:
 assert n in ((9,7,1,15),(10,6,0,16))
 if n[3]==16:
  assert (sum(e)==18 and e[3]>=15) or (sum(e)==21 and e[3]==16)
assert not P[16,22,22]
for n,e in P[22,22,22]:
 assert n[3]>=20
 if all(x%2==0 for x in n):
  assert (sum(e)==21 and e[3]>=20) or (sum(e)==24 and n==(10,0,0,22) and e in ((2,0,0,22),(3,0,0,21)))
from runpy import run_path
a=run_path('high-support-bounds.py')
Q,small=a['Q'],a['small']
H=next(B for r,A,x,s,B in small(5) if B.bit_count()==22)
assert all((B&H).bit_count()!=15 for B in Q)
E=next(B for r,A,x,s,B in small(6) if B.bit_count()==21)
assert not any(B&~E==0 for B in Q)
print('All exact support-seventeen checks passed.')
