#!/usr/bin/env python3
"""Independent literal physical load and central cut audit of the 3-small extension."""
from itertools import permutations,combinations
from collections import Counter
from pathlib import Path
import sys

P=[(a,b) for a in range(5) for b in range(5) if abs(a-b)<=1]
T=[[]]+[[k]for k in P]+[[(i,i+1),(i+1,i)]for i in range(4)]
pal=[(0,)+k for k in permutations((1,2,3))]
def xors(a):
    t=0
    for v in a:t^=v
    return t
def coords(z,b):
    p,v=divmod(z,16)
    w=[2*(p>>j&1)+(v>>j&1) for j in range(4)]
    w.append(1^xors(w))
    return tuple((0,2,1,3)[x] for x in w) if b else tuple(w)

def compare(line):
    w=line.split();small=int(w[0],16);sc=tuple(map(int,w[1]))
    z=[int(k,16) for k in w[2:]]
    B=sum(z[i]<<(64*i)for i in range(4))
    BC=z[4:20];expectedM=sum(z[20+i]<<(64*i) for i in range(4))
    needs=z[24:40];isH,fit=z[40:]
    bs=[coords(i,True)for i in range(256)if B>>i&1]
    ss=[(i&3,i>>2,3^(i&3)^(i>>2))for i in range(16)if small>>i&1]
    allowed={i for i in range(256) if not any(a[4]==x and b[4]==y and a[:3]==b[:3]
                 for a in [coords(i,False)] for b in bs for x,y,t in ss)}
    allowed={i for i in allowed if (i&240)+((i&15)^(i>>4)) in allowed}
    assert expectedM==sum(1<<i for i in allowed)
    assert isH==any(all(16*q+v in allowed for q in range(16))for v in range(16))
    D=set()
    for i in allowed:
        a=coords(i,False)
        for b in bs:
            u=tuple(x^y for x,y in zip(a[:4],b[:4]))
            for x,y,t in ss:D.add(u[:3]+(u[3]^t,a[4]^x,b[4]^y))
    D={tuple(m[j] for j in d)for m in pal for d in D}
    assert fit==all(len({d[:i]+(d[i]^d[j],)+d[i+1:j]+d[j+1:] for d in D})==256
                    for i,j in combinations(range(6),2))
    for i in range(16):
        sm=4*(i>>3)
        for r,s in P:
            direct=True
            if i:
                direct=any(r+c+sc[sm]>=4 and s+d+sc[7^sm]>=4 for c,d in T[BC[i]])
            flip=any(r+d+sc[sm+2]>=4 and s+c+sc[7^(sm+2)]>=4 for c,d in T[BC[15^i]])
            assert (direct and flip)==any(r>=4-c and s>=4-d for c,d in T[needs[i]])
    return 0 if not isH else 2 if fit else 1

if __name__=='__main__':
    C=Counter(map(compare,Path(sys.argv[1]).read_text().splitlines()))
    assert C=={0:24,1:24,2:24},C
    print('PASS 72 literal contexts (24 no H, 24 relative-negative, 24 relative-positive); all 16 paired target cuts')
