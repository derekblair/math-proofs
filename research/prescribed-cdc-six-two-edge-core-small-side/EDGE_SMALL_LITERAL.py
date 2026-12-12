#!/usr/bin/env python3
"""Direct six-coordinate verification of the independent packed endpoint."""
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys
code=[[]]+[[(a,b)] for a in range(5) for b in range(5) if abs(a-b)<=1]
code += [[(a,a+1),(a+1,a)] for a in range(4)]
pai={frozenset(x):i for i,x in enumerate(code)}
col=([0,2,1,3],[0,3,1,2])
def read(path):
    v=defaultdict(list)
    for t in Path(path).read_text().splitlines():
        k,f,*c=t.split()
        v[int(k)].append((int(f,16),list(map(int,c))))
    return v
def decode(f,n):
    for b in range(4**(n-1)):
        if f>>b&1:
            z=[b>>(2*i)&3 for i in range(n-1)]
            s=1
            for q in z:s^=q
            yield z+[s]
def labels(s):
    return [j for j in range(6) if s>>j&1]
def shape(x,y,ls,rs):
    v=[0]*16
    for a,b in product(decode(x,len(ls)),decode(y,len(rs))):
        load=[0]*6
        for j,q in zip(ls,a):load[j]=col[0][q]
        for j,q in zip(rs,b):load[j]=col[1][q]
        assert load[0]^load[1]^load[2]^load[3]^load[4]^load[5]==1
        for palette in [(0,1,2,3),(0,1,3,2)]:
            q=sum(palette[t]<<(2*j) for j,t in enumerate(load[:5]))
            v[q>>6]|=1<<(q&63)
    return v
def caps(a,b,ls,rs):
    v=[]
    for m in range(1,32):
        x=sum((m>>j&1)<<i for i,j in enumerate(ls))
        y=sum((m>>j&1)<<i for i,j in enumerate(rs))
        w=set()
        for (a0,a1),(b0,b1) in product(code[a[x]],code[b[y]]):
            w.add((min(4,a0+b0,1+a1+b1),min(4,a1+b1,1+a0+b0)))
        r=frozenset(q for q in w if not any(q!=z and q[0]<=z[0] and q[1]<=z[1]for z in w))
        v.append(pai[r])
    return v
def main():
    records=read(sys.argv[1])
    n=0
    for s in [3,5,12,7,11,13]:
        ls,rs=labels(s),labels(s^63)
        for i,((a,ca),(b,cb)) in enumerate(product(records[len(ls)],records[len(rs)])):
            if i%113:continue
            val=[a,b,*shape(a,b,ls,rs),*caps(ca,cb,ls,rs)]
            print(s,i,*[format(q,'x')for q in val])
            n+=1
    print('literal controls',n,file=sys.stderr)
if __name__=='__main__':main()
