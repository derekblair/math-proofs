from itertools import product
from collections import Counter
# h1 saves four with a short zero, h3 or h4 saves one.
z1=[0,4,2,3,1]
P={}
for sizes in [(16,16,16),(16,16,22),(16,22,22),(22,22,22)]:
    def pp(i,j):
        p,q=sizes[i],sizes[j]
        return (8,10,12,16) if p==q==16 else (20,22) if p==q==22 else range(14,17)
    hs=set()
    for ab,ac,bc in product(pp(0,1),pp(0,2),pp(1,2)):
        for t in range(23):
            V=(t,ab-t,ac-t,bc-t,sizes[0]-ab-ac+t,sizes[1]-ab-bc+t,sizes[2]-ac-bc+t)
            n=(32-(sum(sizes)-(ab+ac+bc)+t),sum(V[4:]),sum(V[1:4]),V[0])
            if min(V)<0 or min(n)<0 or n[0]<8:continue
            hs.add(n)
    out=set()
    for n in sorted(hs):
        for e in product(*(range(i+1) for i in n)):
            if sum(e) not in (12,18,21,24) or 32-n[0]+e[0]>24:continue
            h=[0]*5
            for i in range(4):h[i]+=n[i]-e[i];h[i+1]+=e[i]
            z=min(12,h[1]);v=min(12-z,h[3]+h[4]);count=sum(a*b for a,b in zip(z1,h))-4*z-v
            if count<=12:out.add((n,e))
    P[sizes]=out
    print(sizes,sorted(out))
for n,e in P[16,16,16]:
    assert n==(16,0,0,16) or (n in ((8,12,0,12),(12,4,4,12)) and e==(0,0,0,12))
assert P[16,16,22]=={((10,6,0,16),(j,2-j,0,16)) for j in (0,1,2)}
assert not P[16,22,22]
assert P[22,22,22]=={((10,0,0,22),(0,0,0,21)),((10,0,0,22),(2,0,0,22))}
