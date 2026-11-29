"""Literal five-mark tree, a monochromatic-cherry lift, and two expansion orders."""
from collections import defaultdict
from pathlib import Path
import sys

def build(mode):
    k=18
    word=(2,3,4,0,2,3,4,1)*2
    marked=[(0,0),(0,1),*((i,z) for i,z in enumerate(word,1)),(17,0),(17,1)]
    E=[(i,i+1) for i in range(k-1)]
    F=defaultdict(list)
    for parent, label in marked:
        E.append((parent,k))
        F[label].append((k+1,k+2))
        E.extend([(k,k+1),(k,k+2)])
        k+=3
    S=[]
    for pairs in F.values():
        order=[x for a in (0,1) for pair in pairs for x in [pair[a]]] if mode=="twin" else [x for pair in pairs for x in pair]
        S.extend(zip(order,order[1:]+order[:1]))
    return k,E,S

if __name__=="__main__":
    mode=sys.argv[1]
    assert mode in ("twin","adjacent")
    n,T,S=build(mode)
    print(n,len(T),len(S))
    for u,v in T+S: print(u,v)
