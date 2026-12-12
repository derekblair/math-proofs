from fractions import Fraction
from itertools import combinations_with_replacement
F=(4,8,16,32)
def hit(d,m,s,k):
 assert m>=0 and s>=0 and m+s<=d and 0<=k<=s
 return tuple(t for t in F if d+m+2*s+k<=t<=d+2*m+6*s)
clean=[]
for d in range(3,9):
 clean.append([(s,k) for s in range(d+1) for k in range(s+1)
               if not hit(d,d-s,s,k)])
assert clean==[[],[],[(0,0),(4,3),(4,4)],[(3,2),(3,3)],
               [(2,1),(2,2)],[(1,0),(1,1)]]
for d,S,t in [(8,[0],16),(8,range(6,9),32),(9,[3,5,6,7],32),
               (10,[2,4,5,6],32),(11,[1,4,5],32),(10,range(4,7),32)]:
 assert all(t in hit(d,d-s,s,k) for s in S for k in range(s+1))
palette=[]
for d in range(3,7):
 for u in range(1,d+1):
  for s in range(d-u+1):
   m=d-u-s
   if d==3 and s==0:continue
   if Fraction(9-d,u)<=2:continue
   for k in range(s+1):
    if not hit(d,m,s,k):palette.append((d,u,m,s,k))
assert sorted(palette)==[(3,1,0,2,2),(4,1,2,1,1),(5,1,0,4,4),
                 (5,1,4,0,0),(6,1,2,3,3)]
mt=[P for P in palette if P[2]>0]
assert all(k==s for _,_,_,s,k in palette)
count=0
for A,B in combinations_with_replacement(mt,2):
 d=A[0]+B[0]-2;m=A[2]+B[2]-1;s=A[3]+B[3]
 t=16 if d<=7 or m==7 else 32
 assert all(t in hit(d,m,s,k) for k in range(s+1))
 count+=1
assert count==6
assert Fraction(7*100,3)-6==Fraction(682,3)
print("clean short palette and six clean pair families: exact")
print("dirty expensive palette:",palette)
print("all six feasible M-shared expensive pairs forbidden; S-shared require two long corners")
print("bare charge bound 10; original order coefficient",Fraction(682,3))
