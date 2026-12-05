"""Check the support enumeration and rational proof trees with stdlib only."""
from itertools import product,combinations,permutations
from functools import cache
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
import json
T=list(t for t in product((-1,0,1),repeat=4)if min(t)==-1 and max(t)==1)
m=(1<<len(T))-1
CV=[sum(1<<i for i in range(4)if t[i])for t in T]
N=[sum(1<<j for j,u in enumerate(T)if {(a,b)for a,b in zip(t,u)if a*b==-1}=={(1,-1),(-1,1)})for t in T]
def bits(x):
 while x:
  a=x&-x;yield a.bit_length()-1;x^=a
def cliques(d,space=m):
 if d==0:yield ();return
 for i in bits(space):
  space^=1<<i
  for r in cliques(d-1,space&N[i]):yield (i,)+r
@cache
def masks(mask,prefix):
 if not mask:return ((1<<prefix),) if CV[prefix]==15 else ()
 def sub(i,cv,b):
  if i==len(S):
   if cv==15:yield b
  else:
   yield from sub(i+1,cv,b)
   yield from sub(i+1,cv|CV[S[i]],b|1<<S[i])
 S=list(bits(mask))
 return tuple(sub(0,CV[prefix],1<<prefix))
@cache
def common(B):
 if not B:return m
 i=(B&-B).bit_length()-1
 return common(B^(1<<i))&N[i]
def supports(k):
 pools=[]
 for a in cliques(k):
  A=sum(1<<i for i in a)
  p=[common(A^(1<<i))&~((2<<i)-1)for i in a]
  def rec(i,left,prev):
   if i==k:yield tuple(tuple(T[j]for j in bits(b))for b in prev);return
   for b in masks(left&p[i],a[i]):
    yield from rec(i+1,left&common(b),prev+(b,))
  yield from rec(0,m,())
perms=list(permutations(range(4)))
def canonical(b):
 return min(tuple(sorted(tuple(sorted(tuple(t[i]for i in p)for t in c))for c in b))for p in perms)
def upper(b,s):
 C=sum(b,());tag=sum(([i]*len(t)for i,t in enumerate(b)),[]);sz=4+len(C)
 E={(u,v)if d==1 else (v,u)for (u,v),d in zip(combinations(range(4),2),s)if d}
 for k,t in enumerate(C,4):
  E|={(k,i)if f==1 else (i,k)for i,f in enumerate(t)if f}
 for u,v in E:
  if any((v,w) in E and (w,u) in E for w in range(sz)):return
 for u,v in product(range(4),repeat=2):
  if u!=v and (u,v)not in E and (v,u)not in E and not any((u,w)in E and(w,v)in E for w in range(sz)):return
 for u,v in product(range(4,sz),repeat=2):
  if u!=v and tag[u-4]==tag[v-4] and not any((s,u)in E and(v,s)in E for s in range(4)):E.add((u,v))
 return [[1 if i==j else 3 if (i,j)in E else 0 for j in range(sz)]for i in range(sz)]
def expected(k):
 st=list(supports(k)); b=set(map(canonical,st))
 keys=set()
 for sig in b:
  ts=sum(sig,())
  dirs=[]
  for u,v in combinations(range(4),2):
   dirs.append(tuple(d for d,f,r in ((0,u,v),(1,u,v),(-1,v,u))if not d or not any(t[f]==1 and t[r]==-1 for t in ts)))
  for s in product(*dirs):
   if upper(sig,s)is not None:keys.add((sig,s))
 return len(st),len(b),keys
def verify(k):
 raw,rep,want=expected(k)
 hist=Counter();seen=set()
 for line in Path(f'result-{k}.jsonl').read_text().splitlines():
  b,s,a=json.loads(line)
  b=tuple(tuple(tuple(t)for t in g)for g in b);s=tuple(s)
  key=b,s;assert key in want-seen;seen.add(key)
  R=upper(b,s);n=len(R)
  def rec(A,node):
   ty,*d=node;hist[ty]+=1
   if ty=='dual':
    y=list(map(Q,d[0]));assert len(y)==len(A)
    assert min(y)>=0 and sum(y)>=1
    assert all(sum(v*row[c]for v,row in zip(y,A))<=1 for c in range(n))
   else:
    assert ty=='branch'
    U,children=d
    assert 2<=len(U)<n and U==sorted(set(U)) and min(U)>=0 and max(U)<n
    rows=sorted({tuple(1 if j in U else v for j,v in enumerate(R[i]))for i in U})
    for row,child in zip(rows,children,strict=True):rec(A+[row],child)
  rec(R,a)
 assert seen==want
 print(k,'raw',raw,'canonical',rep,'templates',len(seen),dict(hist),flush=True)
if __name__=='__main__':
 assert len(list(cliques(7)))==0
 for k in (3,4,5,6):verify(k)
