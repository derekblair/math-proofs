"""Maximum induced-path edge length in the 5-dimensional cube."""
k=5
A=[sum(1<<(u^(1<<i)) for i in range(k)) for u in range(1<<k)]
ct=[0]*(1<<k); best=()
def rec(p,blocked):
 global best
 ct[len(p)-1]+=1
 if len(p)>len(best):best=p
 u=p[-1]
 cand=A[u]&~blocked
 while cand:
  a=cand&-cand;cand^=a
  rec(p+(a.bit_length()-1,),blocked|A[u])
# By cube automorphism, normalize the first vertex 0, first edge 0--1,
# and second edge 1--3. Those are necessarily distinct flip coordinates.
rec((0,1,3),A[0]|A[1])
assert len(best)-1==13
assert ct[13] and not any(ct[14:])
for i,x in enumerate(best):
 assert all((x^y).bit_count()==1 if j==i+1 else (x^y).bit_count()>1
            for j,y in enumerate(best[i+1:],i+1))
print("Normalized induced path counts by edge length from 2:",ct[2:14])
print("Exact maximum:",len(best)-1,"one witness:",best)
