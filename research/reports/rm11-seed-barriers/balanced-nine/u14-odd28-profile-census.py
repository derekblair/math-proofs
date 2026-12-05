from itertools import product, combinations_with_replacement
from collections import Counter
# h1 saves four with a short zero, h3 or h4 saves one.
z1=[0,4,2,3,1]
P={}
for sizes in [s for s in combinations_with_replacement((16,22,28),3) if 28 in s]:
    def pp(i,j):
        p,q=sizes[i],sizes[j]
        return (0,4,6,8,10,12,16) if p==q==16 else (26,28) if p==q==28 else range(p+q-30,min(p,q)+1)
    hs=set()
    for ab,ac,bc in product(pp(0,1),pp(0,2),pp(1,2)):
        for t in range(29):
            V=(t,ab-t,ac-t,bc-t,sizes[0]-ab-ac+t,sizes[1]-ab-bc+t,sizes[2]-ac-bc+t)
            n=(32-(sum(sizes)-(ab+ac+bc)+t),sum(V[4:]),sum(V[1:4]),V[0])
            if min(V)<0 or min(n)<0 or n[0]<2:continue
            hs.add(n)
    out=set()
    for n in sorted(hs):
        for e in product(*(range(i+1) for i in n)):
            if sum(e) not in (12,18,21,24,30) or 32-n[0]+e[0]>30:continue
            h=[0]*5
            for i in range(4):h[i]+=n[i]-e[i];h[i+1]+=e[i]
            z=min(18,h[1]);v=min(18-z,h[3]+h[4]);count=sum(a*b for a,b in zip(z1,h))-4*z-v
            if count<=12:out.add((n,e))
    P[sizes]=out
    print(sizes,sorted(out))

assert P[16,16,28]=={((4,12,0,16),(j,2-j,0,16)) for j in range(3)}
assert not P[16,22,28]
assert not P[16,28,28]
assert not P[22,28,28]
assert P[28,28,28]=={((4,0,0,28),(2,0,0,28))}
for n,e in P[22,22,28]:
 assert n[3]>=21
 assert (sum(e)==21 and e[3]==21) or (sum(e)==24 and n==(4,6,0,22) and e[3]==22)
