from itertools import combinations
from collections import Counter
V=range(7)
E=set(combinations(V,2))-{(1,2),(3,4),(5,6)}
A=[F for F in combinations(V,3) if all(e in E for e in combinations(F,2))]
assert len(A)==20
count=0
for faces in combinations(A,12):
    mult=Counter(e for F in faces for e in combinations(F,2))
    if set(mult)!=E or any(mult[e]!=2 for e in E):
        continue
    count+=1
    N={i:set() for i in range(1,7)}
    for F in faces:
        if 0 in F:
            _,i,j=F
            N[i].add(j);N[j].add(i)
    assert all(len(ns)==2 for ns in N.values())
    seen={1}
    while (more:=seen | set().union(*(N[v] for v in seen)))!=seen:
        seen=more
    assert len(seen)==3
assert count==4
print("20 possible faces, 4 exact covers, all apex links 3+3")

options=((2,(6,)),(2,(3,3)),(3,(5,)),(4,(4,)),(5,(3,)),(8,()))
V=range(8)
result=[]
for order,cycles in options:
    path=[0,*range(2,order),1]
    missing={tuple(sorted((x,y))) for x,y in zip(path,path[1:])}
    i=order
    for n in cycles:
        ring=list(range(i,i+n))
        i+=n
        missing.update(tuple(sorted((x,y))) for x,y in zip(ring,ring[1:]+ring[:1]))
    assert i==8
    E=set(combinations(V,2))-missing
    assert len(E)==21 and sorted(sum(v in e for e in E) for v in V)==[5]*6+[6]*2
    A=[F for F in combinations(V,3) if all(e in E for e in combinations(F,2))]
    count=0
    for faces in combinations(A,14):
        mult=Counter(e for F in faces for e in combinations(F,2))
        if set(mult)==E and all(mult[e]==2 for e in E):count+=1
    assert count==0
    result.append((order,cycles,len(A),count))
print("eight-vertex complement types and edge-double cover counts:",result)
