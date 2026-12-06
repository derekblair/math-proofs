from itertools import combinations,permutations
V=range(6); E=list(combinations(V,2))
def norm(e):return tuple(sorted(e))
def canon(S):return min(tuple(sorted(norm((p[a],p[b]))for a,b in S))for p in permutations(V))
Cs={}
for bits in range(1<<len(E)):
 S={e for i,e in enumerate(E)if bits>>i&1}
 N=[{b if a==i else a for a,b in S if i in (a,b)}for i in V]
 if any(len(ns)>4 for ns in N):continue
 Z={0}
 while (T:=Z|set().union(*(N[x]for x in Z)))!=Z:Z=T
 if len(Z)<6:continue
 if any(sum(norm(c)in S for c in combinations(A,2))==3 and sorted(len(N[x]&set(A))for x in A)==[1,1,2,2] for A in combinations(V,4)):continue
 if any(any(not any(norm(c)in S for c in combinations(A,2)) for A in combinations(N[x],3)) for x in V if len(N[x])>=4):continue
 if len(S)==9 and all(len(n)==3 for n in N) and any(all(norm(c)not in S for c in combinations(A,2))for A in combinations(V,3)):continue # K3,3
 K=tuple(sorted(len(n)for n in N))
 if K not in Cs:Cs[K]=canon(S)
 else:assert Cs[K]==canon(S)
assert sorted(Cs)==[(2,4,4,4,4,4),(3,3,3,3,4,4),(3,3,4,4,4,4),(4,4,4,4,4,4)]
print('six-block quotient degree envelopes',sorted(Cs))
