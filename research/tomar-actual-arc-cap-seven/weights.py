"""Complete six-unmatched-line local census and shared-line pairing constraints."""
from collections import Counter
from itertools import combinations,product
U=[p for p in product(range(3),repeat=3)if next((u for u in p if u),0)==1]
L=[tuple(p for p,x in enumerate(U)if sum(a*b for a,b in zip(x,v))%3==0)for v in U]
assert len(L)==13 and all(len(l)==4 for l in L)
names={(1,1,6,5,0):'A',(0,3,6,3,1):'B',(0,4,3,6,0):'C',(0,2,9,0,2):'D'}
expect={'A':468,'B':936,'C':234,'D':78}
out={};nums=Counter()
for S in combinations(range(13),6):
 R=[5-sum(p in L[j]for j in S)for p in range(13)]
 prof=tuple(R.count(i)for i in range(1,6));name=names[prof]
 line=lambda j:tuple(sorted(R[i]for i in L[j]))
 un=Counter(line(j)for j in S);m=Counter(line(j)for j in range(13)if j not in S)
 assert name not in out or out[name]==(prof,un,m)
 out[name]=(prof,un,m);nums[name]+=1
assert nums==expect
for p in sorted(out):print(p,nums[p],out[p])
cases={}
for X in product(range(9),repeat=4):
 if sum(X)!=8:continue
 O=[out[n]for n in 'ABCD']
 r=[sum(a*s[0][k]for a,s in zip(X,O))for k in range(5)]
 if any(v%(k+1) for k,v in enumerate(r)):continue
 matched=Counter()
 for a,s in zip(X,O):
  for t,n in s[2].items():matched[t]+=a*n
 if any(v%2 for v in matched.values()):continue
 r=[v//(k+1)for k,v in enumerate(r)]
 cases[X]=(40-sum(r),*r)
assert cases=={(0,0,8,0):(4,0,16,8,12,0),(2,2,0,4):(4,2,8,20,4,2),
               (4,0,4,0):(3,4,10,12,11,0),(8,0,0,0):(2,8,4,16,10,0)}
print('All integrality profiles with shared-line pairing:',dict(sorted(cases.items())))
assert cases[2,2,0,4][4]==4<out['A'][0][3]==5
