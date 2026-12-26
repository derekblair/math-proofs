from itertools import combinations_with_replacement
from functools import cache
from collections import Counter
import sys,json
N=int(sys.argv[1]) if len(sys.argv)>1 else 31
D=N-16
assert N in (29,30,31)
def code(tree):return '('+''.join(s+code(t) for s,t in tree)+')'
@cache
def rooted(n):
 if n==1:return ((),)
 pool=tuple((b,s,T) for b in range(1,n) for T in rooted(b) for s in '+-')
 def fill(rem,st,L):
  if rem==0:yield tuple(sorted(L,key=lambda item:item[0]+code(item[1])));return
  for i in range(st,len(pool)):
   b,s,T=pool[i]
   if b>rem:break
   yield from fill(rem-b,i,L+((s,T),))
 a=tuple(fill(n-1,0,()))
 assert len(set(map(code,a)))==len(a)==[0,1,2,7,26,107,458,2058][n]
 return a
def parse(k):
 def term(i):
  assert k[i]=='('
  items=[];i+=1
  while k[i]!=')':
   s=k[i];assert s in '+-'
   t,i=term(i+1);items.append((s,t))
  return tuple(items),i+1
 T,end=term(0);assert end==len(k) and code(T)==k
 return T
def grow(T):
 A=[];O=[]
 def sub(t):
  i=len(A);A.append(0);O.append(0)
  for s,B in t:
   j=sub(B);A[i]|=1<<j;A[j]|=1<<i
   if s=='+':O[i]|=1<<j
   else:O[j]|=1<<i
  return i
 sub(T)
 return A,O
def qualified(n,T):
 if n<=2:return False
 A,O=grow(T)
 if max(int.bit_count(a) for a in A)!=2:return True
 if n not in (3,5,7):return False
 # A consistently alternating path's internal vertices are all sources/sinks.
 return all((o.bit_count()!=1) for a,o in zip(A,O) if a.bit_count()==2)
eligible=tuple((b,code(T),T) for b in range(2,8) for T in rooted(b) if qualified(b,T))
def forests(e):
 def rec(rem,start,L):
  if rem==0:yield L;return
  for j in range(start,len(eligible)):
   b,k,T=eligible[j]
   if b-1>rem:break
   yield from rec(rem-b+1,j,L+(T,))
 return tuple(rec(e,0,()))
inc={e:forests(e) for e in range(2,7)}
assert [len(inc[e]) for e in range(2,7)]==[4,10,81,402,2197]
ids={e:set() for e in inc}; stats=Counter(); prev=Counter()
for line in sys.stdin:
 x=json.loads(line);t=x['t'];e=14-t
 assert e in inc
 S=tuple(x['s'])
 assert tuple(sorted(S))==S and S not in ids[e]
 ids[e].add(S)
 W=tuple(('+',parse(s)) for s in S)
 assert sum(len(grow(T)[0]) for s,T in W)==t
 for inward in inc[e]:
  q=len(inward); assert q<=D
  U=tuple(('-',T) for T in inward)+(('-',()),)*(D-q)+(('+',()),)+W
  T=tuple(sorted(U,key=lambda item:item[0]+code(item[1])))
  A,O=grow(T);assert len(A)==N
  stats[e]+=1
  print(json.dumps({'e':e,'adj':A,'out':O},separators=(',',':')))
assert dict((e,len(rows)) for e,rows in ids.items())=={2:40415,3:1435,4:143,5:15,6:3}
assert sum(stats.values())==200214 and dict(stats)=={2:161660,3:14350,4:11583,5:6030,6:6591}
print('independent literal inward counts', {e:len(T) for e,T in inc.items()},'outer counts',{e:len(rows) for e,rows in ids.items()},'joined',dict(sorted(stats.items())),file=sys.stderr)
