"""Replay the P4 reciprocal-path endpoint obstruction from protected atlas rows."""
from collections import Counter
from itertools import combinations,product
from json import loads
from pathlib import Path
from sys import argv
atlas=Path(argv[1])
def protected(f):
    for t in loads((atlas/f'ATLAS-{f}.log').read_text())['types']:
        q=t['maxThreshold']
        if q!='inf' and q<=6-2*(f-8):continue
        W=t['adj']; H=[i for i,a in enumerate(W) if a.bit_count()==4]
        if any((W[i]&W[j]).bit_count()>=13-f for i,j in combinations(H,2)):continue
        yield W,H
def edge(W,i,j):return W[i]>>j&1
r8=list(protected(8));r9=list(protected(9));r10=list(protected(10))
assert tuple(map(len,(r8,r9,r10)))==(7,48,335)
T=Counter();U=Counter();O=Counter()
for W,H in r10:
    for P in combinations(H,4):
        E=[i for i in P if sum(edge(W,i,j) for j in P)==1]
        J=set(P)-set(E)
        if len(E)!=2 or any(sum(edge(W,i,j) for j in P)!=2 for i in J):continue
        # The original link is triangle-free; hence internal-degree sequence 1,1,2,2 gives P4.
        a,b=E
        R=[[i for i in range(10) if i not in P and edge(W,i,u) and not any(edge(W,i,j) for j in J)] for u in E]
        for x,y in product(*R):
            if x!=y and (edge(W,x,b) or edge(W,y,a)):continue
            T[len(H),x==y]+=1
for rows,count in ((r8,O),(r9,U)):
    for W,H in rows:
        for i,j in combinations((i for i,a in enumerate(W) if a.bit_count()==2),2):
            if W[i]!=W[j]:continue
            s=tuple(sorted(w.bit_count() for i,w in enumerate(W) if W[j]>>i&1))
            count[s,len(H)]+=1
assert T=={(4,True):30,(5,True):30},T
assert U=={((4,4),2):3,((4,4),3):1,((3,4),1):1},U
assert O and all(s==(4,4) for s,h in O),O
print("protected row counts:",len(r8),len(r9),len(r10))
print("P4 endpoint pairs by (degree-ten high slots, coincide):",sorted(T.items()))
print("identical low receivers at degree nine by (parent codegrees, high slots):",sorted(U.items()))
print("identical low receivers at degree eight by (parent codegrees, high slots):",sorted(O.items()))

E4=Counter(); H5=Counter()
for W,H in r10:
    for P in combinations(H,4):
        E4[len(H),sum(edge(W,i,j) for i,j in combinations(P,2))]+=1
    if len(H)==5:
        H5[tuple(sorted(sum(edge(W,i,j) for j in H) for i in H))]+=1
assert E4=={(4,1):2,(4,2):6,(4,3):15,(5,3):15}
assert H5=={(2,2,2,2,2):3}
print('four high slots selected at degree ten, by (all high slots, induced edges):',sorted(E4.items()))
print('five high slots induce:',sorted(H5.items()))

H3PATH=Counter();HIGHLOW=Counter()
for W,H in r10:
    for P in combinations(H,3):
        if sum(edge(W,i,j) for i,j in combinations(P,2))!=2:continue
        ends=[i for i in P if sum(edge(W,i,j) for j in P)==1]
        for x in H:
            if x in P: continue
            flag=tuple(sum(edge(W,x,j) for j in row) for row in (ends,set(P)-set(ends)))
            H3PATH[len(H),*flag]+=1
for W,H in r9:
    for v in W:
        if v.bit_count()!=2 or v & ~sum(1<<i for i in H):continue
        HIGHLOW[len(H),sum(edge(W,i,j) for i,j in combinations(H,2))]+=1
assert H3PATH and all(a==1 and b==0 for (_,a,b) in H3PATH),H3PATH
assert HIGHLOW=={(2,0):14,(3,1):8},HIGHLOW
print("extra high vertices meeting a high P3, by (number high, adjacent endpoints, adjacent middle):",sorted(H3PATH.items()))
print("degree-nine low slots with both neighbors high, by (number high, induced edges):",sorted(HIGHLOW.items()))
