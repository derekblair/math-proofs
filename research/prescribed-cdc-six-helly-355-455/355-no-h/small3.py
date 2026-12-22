#!/usr/bin/env python3
"""Lower physical colors and paired upper cut stencils from exact 4-mark input."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
import sys

PAL=(0,3,1,2)
def sh(i,p):
    return sum((i>>k&1)<<p[k] for k in range(4))
def read(path):
    P=defaultdict(set)
    for line in Path(path).read_text().splitlines():
        raw,cs=line.split();F=int(raw,16);C=tuple(map(int,cs))
        if sum(C[1<<i]>0 for i in range(4))!=3:continue
        if F.bit_count()==16:continue
        for p in permutations(range(4)):
            if any(bool(C[1<<i])!=(p[i]<3) for i in range(4)):continue
            cc=[0]*8
            for i in range(16):
                t=sh(i,p)
                if t<8:cc[t]=C[i]
            h=set()
            for z in range(64):
                if not F>>z&1:continue
                w=[z>>(2*i)&3 for i in range(3)];w.append(1^w[0]^w[1]^w[2])
                t=[0]*4
                for i in range(4):t[p[i]]=w[i]
                assert t[3]==0 and t[0]^t[1]^t[2]==1
                h.add(t[0]+4*t[1])
            if any(all(z^d in h and z^(2*d) in h for z in h) for d in (1,4,5)):continue
            P[frozenset(h)].add(tuple(cc))
    assert len(P)==58
    return P

def run(path):
    P=read(path)
    minima={S for S in P if not any(T<S for T in P)}
    assert sorted(map(len,minima))==[4]*3+[12]*3
    U=defaultdict(set)
    for S,cs in P.items():
        q=max((m for m in minima if m<=S),key=lambda f:(len(f),sorted(f)))
        U[q].update(cs)
    V=[[]]+[[(i,j)] for i in range(5) for j in range(5) if abs(i-j)<=1]+[
        [(i,i+1),(i+1,i)] for i in range(4)]
    V=[set(a) for a in V]
    for f,c in sorted(U.items(),key=lambda q:(len(q[0]),sorted(q[0]))):
        raw=sum(1<<(PAL[z&3]+4*PAL[z>>2]) for z in f)
        pairs=[]
        for m in range(4):
            pts={(x[m],x[7^m]) for x in c}
            pts={p for p in pts if not any(p!=q and p[0]<=q[0] and p[1]<=q[1] for q in pts)}
            pairs.append(V.index(pts))
        print(hex(raw)[2:],*pairs)

def exact(path):
    P=read(path)
    minima=sorted((f for f in P if not any(g<f for g in P)),key=lambda t:(len(t),sorted(t)))
    for f,c in sorted(P.items(),key=lambda t:(len(t[0]),sorted(t[0]))):
        key=max((j for j,g in enumerate(minima) if g<=f),key=lambda j:(len(minima[j]),j))
        def packed(q):
            return sum(1<<(PAL[z&3]+4*PAL[z>>2]) for z in q)
        cap={x for x in c if not any(x!=y and all(a<=b for a,b in zip(x,y)) for y in c)}
        for t in sorted(cap):
            print(f'{packed(f):x}',str(key),f'{packed(minima[key]):x}',''.join(map(str,t)))
if __name__=='__main__':
    (exact if len(sys.argv)>2 and sys.argv[2]=='--exact' else run)(sys.argv[1])
