from gate import *
from collections import Counter
def full(rows,b):
 # max dual by floating and exact checks: rows now arbitrary count, col count b.
 a=linprog(-np.ones(len(rows)),A_ub=np.array(rows).T,b_ub=np.ones(b),method='highs')
 assert a.success
 if -a.fun < 1-1e-8:
  z=[F(float(a)).limit_denominator(1000000)for a in -a.ineqlin.marginals]
  assert sum(z)<1 and min(z)>=0 and all(sum(v*w for v,w in zip(row,z))>=1 for row in rows)
  return False,z
 for den in (100,1000,10000,1000000):
  z=[F(float(a)).limit_denominator(den)for a in a.x]
  if sum(z)>=1 and min(z)>=0 and all(sum(xx*rows[i][j]for i,xx in enumerate(z))<=1 for j in range(b)):
   return True,z
 raise AssertionError(a)
def masks_with_ext(bl,B):
 n=len(B)
 for k in range(2,n):
  for vs in combinations(range(n),k):
   R=[]
   for v in vs:
    row=list(B[v])
    for u in vs:row[u]=1
    R.append(tuple(row))
   yield tuple(sorted(set(R)))
def normalize(bl,s):
 rev_bl=[tuple(tuple(-x for x in t) for t in a)for a in bl]
 s2=[[-int(i==j) for j in range(4)]for i in range(4)]
 for (i,j),d in zip(combinations(range(4),2),s):s2[i][j]=int(d==-1);s2[j][i]=int(d==1)
 for i in range(4):s2[i][i]=0
 return rev_bl,matrix(rev_bl,s2)
def dfs(mat,X):
 n=len(mat); X=[list(x) for x in X]
 def rec(rows):
  good,w=full(rows,n)
  if good:return ('dual',w)
  clauses=[(i,g)for i,g in enumerate(X)if all(sum(F(z)*v for z,v in zip(row,w))<1 for row in g)]
  if not clauses:return ('primal',w)
  i,g=min(clauses,key=lambda i:len(i[1]))
  branches=[]
  for row in g:
   ans=rec(rows+[row])
   if ans[0]=='primal':return ans
   branches.append(ans)
  return ('branch',i,branches)
 return rec(mat)
if __name__=='__main__':
 counts=Counter()
 for bl,s,B in candidates():
  rev_bl,R=normalize(bl,s)
  assert R is not None
  for side,(bb,mat) in enumerate(((bl,B),(rev_bl,R))):
   ans=dfs(mat,list(masks_with_ext(bb,mat)))
   if ans[0]!='primal':counts[ans[0],side]+=1;break
  else:
   counts['survivor']+=1
   if counts['survivor']<=12:print('survives both',bl,s,ans[1],flush=True)
 print(counts,flush=True)
