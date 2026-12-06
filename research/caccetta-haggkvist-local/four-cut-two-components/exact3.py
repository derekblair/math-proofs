from fast_family import *
from strong import full
from collections import Counter
from time import monotonic
def orientations(bl):
 all_t=sum(bl,())
 lists=[]
 for i,j in combinations(range(4),2):
  ok1=not any(t[j]==-1 and t[i]==1 for t in all_t)
  ok2=not any(t[i]==-1 and t[j]==1 for t in all_t)
  lists.append(([1] if ok1 else [])+([-1] if ok2 else [])+[0])
 for s in product(*lists):
  S=[[0]*4 for _ in range(4)]
  for (i,j),d in zip(combinations(range(4),2),s):
   if d==1:S[i][j]=1
   if d==-1:S[j][i]=1
  B=matrix(bl,S)
  if B is not None:yield s,B
def clever(B):
 n=len(B); possible=[(x,tuple(set(x)))for x in ()] 
 # Given exact masses w, check proper unions, branching only at a violated disjunction.
 def rec(rows):
  good,w=full(rows,n)
  if good:return ('dual',w)
  den=1
  from math import lcm
  for x in w:den=lcm(den,x.denominator)
  wi=[int(x*den) for x in w]
  scores=[sum(x*y for x,y in zip(row,wi))for row in B]
  all_i=range(n)
  for k in range(2,n):
   for U in combinations(all_i,k):
    mass=sum(wi[j]for j in U)
    if any(mass+scores[i]-sum(B[i][j]*wi[j]for j in U)>=den for i in U):continue
    mask=set(U)
    clause=sorted({tuple(1 if j in mask else z for j,z in enumerate(B[i]))for i in U})
    out=[]
    for row in clause:
     sub=rec(rows+[row])
     if sub[0]=='primal':return sub
     out.append(sub)
    return ('branch',U,out)
  return ('primal',w)
 return rec(B)
if __name__=='__main__':
 from json import dumps
 import sys
 k=int(sys.argv[1]) if len(sys.argv)>1 else 3
 subset=list(families(k));print(k,'raw',len(subset),flush=True)
 D=set(map(canon,subset));print(k,'canon',len(D),flush=True)
 c=Counter()
 def js(a):
  if a[0] in ('dual','primal'):return [a[0],[str(x)for x in a[1]]]
  return [a[0],a[1],[js(x)for x in a[2]]]
 with open(f'result-{k}.jsonl','w') as f:
  for bl in sorted(D):
   for s,B in orientations(bl):
    ans=clever(B); c[ans[0]]+=1
    print(dumps([bl,s,js(ans)],separators=(',',':')),file=f,flush=True)
    if ans[0]=='primal':print('survivor',bl,s,ans[1],c,flush=True);raise SystemExit
 print(c,flush=True)
