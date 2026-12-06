from coarse import *
from math import lcm
def guarded(B,bl):
 clauses=list(macro_clauses(bl,B))
 n=len(B)
 basic=[tuple(1+2*(i==j)for j in range(n))for i in range(4)]
 offset=4
 for t in bl:
  for j in range(4):
   inds={offset+i for i,k in enumerate(t)if k[j]}
   basic.append(tuple(1+2*(i in inds)for i in range(n)))
  offset+=len(t)
 n=len(B)
 m=(1<<n)-1
 def rec(rows,omit):
  cols=[j for j in range(n)if not (omit>>j&1)]
  good,p=full([[row[j]for j in cols]for row in rows],len(cols))
  if good:return ('dual',p)
  w=[F(0)]*n
  for j,v in zip(cols,p):w[j]=v
  d=lcm(*(z.denominator for z in w));a=[int(z*d)for z in w]
  scores=[sum(z*t for z,t in zip(row,a))for row in B]
  total=sum(a)
  for i in range(4,n):
   if a[i] and (scores[i]<d or total+2*a[i]<d):
    sub=rec(rows,omit|1<<i)
    if sub[0]=='primal':return sub
    sub2=rec(rows+[B[i],tuple(1+2*(i==j)for j in range(n))],omit)
    if sub2[0]=='primal':return sub2
    return ('guard',i,[sub,sub2])
  miss=[(len(c),i,c) for i,c in enumerate(clauses) if all(sum(v*z for v,z in zip(row,a))<d for row in c)]
  if miss:
   _,i,clause=min(miss)
   ss=[]
   for row in clause:
    ans=rec(rows+[row],omit)
    if ans[0]=='primal':return ans
    ss.append(ans)
   return ('macro',i,ss)
  include=[j for j in range(n) if j<4 or a[j]]
  for k in range(2,len(include)):
   for U in combinations(include,k):
    mass=sum(a[j]for j in U)
    if any(mass+scores[i]-sum(B[i][j]*a[j]for j in U)>=d for i in U):continue
    un=sum(1<<i for i in U)
    sub=[]
    if not (un&15):
     ans=rec(rows,omit|un)
     if ans[0]=='primal':return ans
     sub.append(('empty',ans))
    if un&15==15:
     ans=rec(rows,omit|(m^un))
     if ans[0]=='primal':return ans
     sub.append(('all',ans))
    for row in sorted({tuple(1 if un>>j&1 else c for j,c in enumerate(B[i]))for i in U}):
     ans=rec(rows+[row],omit)
     if ans[0]=='primal':return ans
     sub.append(('witness',ans))
    return ('union',U,sub)
  return ('primal',w)
 return rec(B[:4]+basic,0)
if __name__=='__main__':
 import sys,json,signal
 start,split=map(int,sys.argv[1:3])
 def encode(x):
  if isinstance(x,F):return str(x)
  if isinstance(x,(list,tuple)):return list(map(encode,x))
  return x
 def timeout(sig,frame):raise TimeoutError
 case=0;c=Counter()
 signal.signal(signal.SIGALRM,timeout)
 for s,S in separator_forms():
  for b in maxsupports(S):
   B=matrix(b,S)
   if B is None:continue
   j=case;case+=1
   if j%split!=start:continue
   try:
    signal.alarm(20)
    ans=guarded(B,b)
   except TimeoutError:ans=('timeout',)
   finally:signal.alarm(0)
   c[ans[0]]+=1
   print(json.dumps(encode((j,s,b,ans)),separators=(',',':')),flush=True)
 print(c,file=sys.stderr)
