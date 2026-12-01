from itertools import combinations,permutations
def edges(B,n,ports,first):
 C={tuple(sorted((i,(i+1)%B))) for i in range(B)}
 deg=[1-int(i in ports) if i<B else 3 for i in range(n)]
 E=set(C);out=[]
 def go(i):
  while i<n and not deg[i]:i+=1
  if i==n:
   seen=set(range(B));q=list(seen)
   for a in q:
    for b,c in E:
     x=c if b==a else b if c==a else None
     if x is not None and x not in seen:seen.add(x);q.append(x)
   if len(seen)==n:out.append(frozenset(E))
   return
  if first and i>=B and deg[i]==3:return
  J=[j for j in range(i+1,n) if deg[j] and (i,j) not in E]
  for K in combinations(J,deg[i]):
   D=deg[i];deg[i]=0;valid=True
   for j in K:
    if first and j>B and deg[j]==deg[j-1]==3:valid=False
    deg[j]-=1
   if valid:
    E.update((i,j) for j in K);go(i+1);E.difference_update((i,j) for j in K)
   for j in K:deg[j]+=1
   deg[i]=D
 go(0)
 return out
for B,n,P in [(7,10,{0,2,4,6}),(8,12,{0,2,4,6}),(9,12,{0,2,4,6})]:
 raw=edges(B,n,P,False);fast=edges(B,n,P,True)
 def key(E):
  ans=[]
  for w in permutations(range(B,n)):
   f=tuple(range(B))+w
   ans.append(tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in E)))
  return min(ans)
 A,B0=set(map(key,raw)),set(map(key,fast))
 assert A==B0 and A
 print('connected-label control',B,n,len(raw),len(fast),len(A))
