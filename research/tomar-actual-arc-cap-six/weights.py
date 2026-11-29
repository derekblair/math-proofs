"""Complete six-unmatched-line local census and shared-line pairing constraints."""
from collections import Counter
from itertools import combinations,product
U=[p for p in product(range(3),repeat=3)if next((u for u in p if u),0)==1]
L=[tuple(p for p,x in enumerate(U)if sum(a*b for a,b in zip(x,v))%3==0)for v in U]
assert len(L)==13 and all(len(l)==4 for l in L)
names={(0,5,6,1,1):'W',(0,6,3,4,0):'X',(1,3,6,3,0):'Y',(2,0,9,2,0):'Z'}
expect={'W':468,'X':234,'Y':936,'Z':78}
out={};nums=Counter()
for S in combinations(range(13),7):
 R=[5-sum(p in L[j]for j in S)for p in range(13)]
 prof=tuple(R.count(i)for i in range(1,6));name=names[prof]
 line=lambda j:tuple(sorted(R[i]for i in L[j]))
 un=Counter(line(j)for j in S);m=Counter(line(j)for j in range(13)if j not in S)
 assert name not in out or out[name]==(prof,un,m)
 out[name]=(prof,un,m);nums[name]+=1
assert nums==expect
for p in sorted(out):print(p,nums[p],out[p])
cases={};occ=Counter()
for X in product(range(8),repeat=4):
 if sum(X)!=7:continue
 O=[out[n]for n in 'WXYZ']
 r=[sum(a*s[0][k]for a,s in zip(X,O))for k in range(5)]
 if any(v%(k+1) for k,v in enumerate(r)):continue
 matched=Counter()
 for a,s in zip(X,O):
  for t,n in s[2].items():matched[t]+=a*n
 if any(v%2 for v in matched.values()):continue
 r=[v//(k+1)for k,v in enumerate(r)]
 if any(a and any(b>u for b,u in zip(s[0],r))for a,s in zip(X,O)):continue
 d=40-sum(r)
 if d*(d-1)//2 >r[3]+r[4]*r[1]:
  print('zero-pair rejection',X,(d,*r));continue
 w,x,y,z=X
 assert not w
 if x and z:continue
 if y and x+y<4:continue
 cases[X]=(d,*r)
assert cases=={(0,3,4,0):(4,4,15,11,6,0),(0,0,6,1):(3,8,9,15,5,0)}
print('Surviving shape counts and membership depths:',cases)
