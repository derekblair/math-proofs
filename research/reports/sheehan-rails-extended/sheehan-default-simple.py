from itertools import permutations
def check(p,S):
 n=len(p);U={p[i]for i in S};D=list(range(2*n))
 def root(x):
  while D[x]!=x:x,D[x]=D[x],D[D[x]]
  return x
 def edge(a,b):
  a,b=root(a),root(b)
  if a==b:return False
  D[a]=b;return True
 for i in range(n-1):
  if i%2 or i not in S:edge(i,i+1)
  if i%2 or i not in U:edge(n+i,n+i+1)
 return all(edge(i,n+p[i])for i in S)

for n in range(2,10,2):
 for p in permutations(range(n)):
  if any(max(p[i:j])-min(p[i:j])==j-i-1 for i in range(n) for j in range(i+2,n+1) if j-i<n):continue
  inv=[p.index(i)for i in range(n)]
  C=[]
  todo=set(range(n))
  while todo:
   A=[min(todo)];q=set(A)
   for i in A:
    for j in (i^1,inv[p[i]^1]):
     if j not in q:A.append(j);q.add(j)
   C.append(q);todo-=q
  if not any(check(p,set.union(*(C[i]for i in range(len(C))if k>>i&1)))for k in range(1,1<<len(C))):
   print('no normalized default',n,p,C)
   quit()
