"""A tree, its marked terminal gadgets, and directed periodic S cycles."""
import sys
from collections import defaultdict

def make(r):
    assert r>=2
    E=[(i,i+1) for i in range(17)]
    marks=[(0,0),(0,1),*((i,z) for i,z in enumerate((2,3,4,0,2,3,4,1)*2,1)),(17,0),(17,1)]
    H=defaultdict(list)
    n=18
    def gadget(p,k):
        nonlocal n
        i=n;n+=1
        E.append((p,i))
        if k==1:return [i]
        return gadget(i,k//2)+gadget(i,k-k//2)
    for i,(p,label) in enumerate(marks):H[label].append(gadget(p,r))
    S=[]
    for G in H.values():
        seq=[(Y[j],i) for j in range(r) for i,Y in enumerate(G)]
        ti=len(S)//r
        S += [(u,v,ti+i) for (u,i),(v,j) in zip(seq,seq[1:]+seq[:1])]
    return n,E,S
if __name__=="__main__":
    n,E,S=make(int(sys.argv[1]))
    print(n,len(E),len(S))
    for e in E+S:print(*e)
