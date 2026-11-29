#!/usr/bin/env python3
"""Exact local link census and completely general common-four matchings."""
from itertools import combinations, permutations
from collections import Counter
import subprocess, sys
G=sys.argv[1]
positive=[]
balanced=[]
total=[]
def decode(s,n):
    assert s[0]==n+63 and len(s)==1+(n*(n-1)//2+5)//6
    A=[set() for _ in range(n)]; z=0
    for j in range(n):
        for i in range(j):
            if ((s[1+z//6]-63)>>(5-z%6))&1:
                A[i].add(j);A[j].add(i)
            z+=1
    assert all(2<=len(P)<=4 for P in A)
    assert all(not(A[i]&A[j]) for i in range(n) for j in A[i])
    return A
def admissible(A,d,H):
    n=len(A)
    # J3 choosing two high marks as leaves.
    if any(j not in A[i] and len(A[i]|A[j]|{i,j})<n
           for i,j in combinations(H,2)):
        return False
    # J4: each pair either touches a high mark (ambient induced there),
    # or has a common F-link neighbor (ambient edge would give K4).
    for J in combinations(range(n),4):
        if sum(sorted(d[v]+2 for v in J)[-2:])<11:continue
        if all(j not in A[i] and (i in H or j in H or A[i]&A[j])
               for i,j in combinations(J,2)):
            return False
    return True

for n in (8,9,10):
    # No edge-count restriction at all.
    lines=subprocess.check_output([G,'-qtd2D4',str(n)]).splitlines()
    S=Counter()
    for s in lines:
        A=decode(s,n)
        d=list(map(len,A));H={i for i in range(n) if d[i]==4}
        if not admissible(A,d,H): continue
        L={i for i in range(n) if d[i]==2}
        deficit=len(L)-len(H)
        rich={i for i in H if len(A[i]&L)>=3}
        S[(deficit,len(rich))]+=1
        if deficit<0:
            positive.append(s)
            assert n==9 and len(L)==0 and len(H)==1 and deficit==-1
        if n in (9,10) and rich:
            assert deficit>len(rich), (s,deficit,rich)
        if deficit==0:
            for i in sorted(H):
                J=sorted(A[i]); assert len(J)==4
                balanced.append((s,i,[d[j]+2 for j in J],[A[j]-{i} for j in J]))
    print('order',n,'generated',len(lines),'admissible',sum(S.values()),
          'deficit/rich counts',sorted(S.items()))
    total.append(len(lines))
assert positive==[b'H?q`qjo',b'H?opuJo']
assert total==[71,305,1853]
print('positive links',positive)
print('balanced high-marked links',len(balanced))
assert len(balanced)==10
assert all(set(scores)<={4,5} for _,_,scores,_ in balanced)
witness=b'G?rF`w'
A=decode(witness,8); d=list(map(len,A))
L=[i for i in range(8) if d[i]==2]
assert len(L)==2 and L[1] not in A[L[0]]
for h in range(8):
    if d[h]!=4:continue
    assert sorted(d[x] for x in A[h])==[2,2,3,3]
    assert all(bool((A[x]&A[y])-{h})==(d[x]==d[y])
               for x,y in combinations(sorted(A[h]),2))
calls=kept=0
for j,(s,h,sc,A) in enumerate(balanced):
    for t,k,tc,B in balanced[j:]:
        occ=0
        for P in permutations(range(4)):
            calls+=1
            if any((sc[i]==sc[l]==5 and B[P[i]]&B[P[l]]) or
                (tc[P[i]]==tc[P[l]]==5 and A[i]&A[l])
                for i,l in combinations(range(4),2)):
                continue
            assert s==t==witness
            assert sum(sc[i]==tc[P[i]]==4 for i in range(4))==1
            occ+=1
        if occ:
            kept+=1
            print('paired survivor',s,h,t,k,occ)
print('pair bijections tested',calls,'surviving marked object pairs',kept)
assert (calls,kept)==(1320,3)
