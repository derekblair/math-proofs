from verify4 import upper,Q
from itertools import combinations
b=(((-1,-1,0,1),(-1,0,1,1)),((1,1,-1,-1),))
s=(-1,0,0,-1,0,-1)
x=list(map(Q,[346,244,208,316,301,312,415]))
x=[a/2185 for a in x]
p=[3,2,1,0,5,4,6];y=[x[j]for j in p]
rev=tuple(tuple(tuple(-x for x in t)for t in c)for c in b)
for w,M in [(x,upper(b,s)),(y,upper(rev,tuple(-a for a in s)))]:
 assert sum(w)==Q(2142,2185) and min(w)>=(1-sum(w))/2
 assert all(sum(v*x for v,x in zip(row,w))>=1 for row in M)
 assert all(sum(v*x for v,x in zip(M[i],w))==1 for i in (0,1,2,3,6))
 for j in range(2,7):
  for U in combinations(range(7),j):
   assert any(sum((1 if j in U else M[i][j])*w[j]for j in range(7))>=1 for i in U)
for omit,weights in [
 ((4,5),['1/3','0','19/378','5/28','23/84','0','79/252','0','23/252','0','0','0']),
 ((5,4),['1/7']*7+['0']*5),
]:
 M=upper(b,s);M[omit[0]][omit[1]]=0
 R=M+[[-a for a in M[i]]for i in (0,1,2,3,6)]
 w=list(map(Q,weights))
 assert min(w)>=0 and sum(w[:7])-sum(w[7:])>=1
 assert all(sum(a*r[j]for a,r in zip(w,R))<=1 for j in range(7))
print('P4 two-type relaxation survives; both one-way lifts excluded by exact duals')
