#!/usr/bin/env python3
"""Literal physical six-load and mark-cut inverse for any indexed role."""
from itertools import product
from pathlib import Path
import sys

L=(0,2,1,3)
R=(0,3,1,2)
swap=(0,1,3,2)
cuts=[frozenset()]+[frozenset([(a,b)])for a in range(5)for b in range(5)if abs(a-b)<=1]
cuts+=[frozenset([(a,a+1),(a+1,a)])for a in range(4)]
encode={r:i for i,r in enumerate(cuts)}
def label(mask):
    return [j for j in range(6) if mask>>j&1]
def transfer(mask,U):
    return sum((mask>>j&1)<<i for i,j in enumerate(U))
def restore(mask,U):
    return sum((mask>>i&1)<<j for i,j in enumerate(U))
def tr(x,s):
    return tuple(s[z] for z in x)
def plus(a,b):
    return tuple(x^y for x,y in zip(a,b))
def asnum(a):
    return sum(v<<(2*i) for i,v in enumerate(a[:5]))
def allf(vec):
    return sum(z<<(64*j) for j,z in enumerate(vec))
def words(f,n):
    return [(f>>(64*i))&((1<<64)-1) for i in range(n)]
def points(f,n):
    return [i for i in range(n) if f>>i&1]
def decodefive(q, miss):
    y=1
    r=[0]*6
    U=[i for i in range(6) if i!=miss]
    for j,i in enumerate(U[:-1]):
        s=2*(q>>(4+j)&1)+(q>>j&1)
        y^=s;r[i]=s
    r[U[-1]]=y
    return tuple(r)
def decodesmall(s, sm):
    U=label(sm)
    out=[]
    for q in points(s,4**(len(U)-1)):
        a=[0]*6
        v=1
        for j,i in enumerate(U[:-1]):
            a[i]=q>>(2*j)&3
            v^=a[i]
        a[U[-1]]=v
        out.append(tuple(a))
    return out
def maxx(s):
    return frozenset((a,b) for a,b in s if not any((a,b)!=(c,d) and c>=a and d>=b for c,d in s))
def fold(a,b):
    return encode[maxx({(min(4,x+u,1+y+v),min(4,y+v,1+x+u)) for (x,y),(u,v) in product(cuts[a], cuts[b])})]
def allowed(a,b):
    return any(x+u>=4 and y+v>=4 for (x,y),(u,v) in product(cuts[a],cuts[b]))
def swapid(a):
    return encode[frozenset((y,x) for x,y in cuts[a])]
def cut(m,a):
    return swapid(a[m^31]) if m&16 else a[m]
def verify(r):
    am,asm,tm,tsm=r[:4]
    f=allf(r[4:8]); c=r[8:24]
    ast,astc=r[24],r[25:29]
    e=allf(r[29:45]); ec=[0]+r[45:76]
    tst,tstc=r[76],r[77:81]
    tgt=allf(r[81:85]); tc=r[85:101]
    ax=[i for i in range(6) if i!=am]
    tx=[i for i in range(6) if i!=tm]
    stab=[tr(x,L) for x in decodesmall(ast,asm)]
    oth=[tr(x,L) for x in decodesmall(tst,tsm)]
    out=set()
    for u,q in product(stab, points(f,256)):
        s=plus(u,tr(decodefive(q,am),R))
        out.add(asnum(s));out.add(asnum(tr(s,swap)))
    assert sum(1<<q for q in out)==e
    assert ec[1:]==[fold(astc[transfer(m,label(asm))],cut(transfer(m,ax),c)) for m in range(1,32)]
    inv=[]
    for q in range(256):
        u=decodefive(q,tm)
        if all(asnum(plus(x,tr(p,R))) not in out for x,p in product(oth,[u,tr(u,swap)])):
            inv.append(q)
    assert sum(1<<q for q in inv)==tgt
    target=[]
    for m in range(16):
        lo=restore(m,tx[:-1]); hi=lo|(1<<tm)
        caps=[]
        for u in range(5):
            for v in range(5):
                if abs(u-v)>1:
                    continue
                j=encode[frozenset([(u,v)])]
                if (not lo or allowed(fold(tstc[transfer(lo,label(tsm))],j),ec[lo])) and allowed(fold(tstc[transfer(hi,label(tsm))],j),ec[hi]):
                    caps.append((4-u,4-v))
        target.append(encode[maxx(set(caps))])
    assert target==tc
def main():
    n=0
    for line in Path(sys.argv[1]).read_text().splitlines():
        verify([int(x,16)for x in line.split()])
        n+=1
    print('PASS exact literal mixed geometry endpoint and inverse controls',n)

if __name__=='__main__':
    main()
