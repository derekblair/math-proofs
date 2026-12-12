from itertools import product
from collections import defaultdict
from functools import lru_cache
from math import comb
def skeletons(d):
 return {
 'star':([], [2*d+2]),
 'one_subdivision': ([(0,1)],[2*d,1]),
 'one_size3_chain': ([(0,1),(1,2)],[2*d-1,0,1]),
 'one_size3_fork': ([(0,1)],[2*d-1,2]),
 'two_size2': ([(0,1),(0,2)],[2*d-2,1,1]),
 'adjacent_unequal': ([(0,1)],[d,d+1]),
 'adjacent_equal_pendant': ([(0,1),(0,2)],[d-1,d,1]),
 'nonadjacent_equal_middle': ([(0,2),(2,1)],[d,d,0]),
 }
def orient(edges,L,signs,P):
 n=len(L)+sum(L); A=[[] for _ in range(n)]
 def arc(a,b):
  A[a].append((b,1));A[b].append((a,0))
 j=len(L)
 for v,m in enumerate(L):
  for i in range(m):
   arc(v,j) if i<P[v] else arc(j,v);j+=1
 for (a,b),s in zip(edges,signs):arc(a,b) if s else arc(b,a)
 assert j==n and sum(map(len,A))==2*(n-1)
 return A
def root(A,v,flip=0,p=-1):
 return '('+''.join(sorted(str(s^flip)+root(A,w,flip,v) for w,s in A[v] if w!=p))+')'
def eligible(A):
 result=0
 for a in A:
  h=[s for w,s in a if len(A[w])==1]
  if h:
   out=sum(s for w,s in a)
   result=max(result,max(out if not s else len(a)-out for s in h))
 return result
def orbit(A):return min(root(A,v,f) for v in range(len(A)) for f in (0,1))
def normalized(A,d):
 raw=set()
 for v,a in enumerate(A):
  if len(a)<=d:continue
  for f in (0,1):
   if sum((s^f)==0 for w,s in a)==d and any((s^f)==1 and len(A[w])==1 for w,s in a):
    raw.add(root(A,v,f))
 return raw
def exceptional(d,E,L):
 H=defaultdict(set); S=defaultdict(set)
 for signs in product(range(2),repeat=len(E)):
  for P in product(*(range(x+1) for x in L)):
   A=orient(E,L,signs,P); raw=normalized(A,d)
   if raw:
    (H if eligible(A)>d else S)[orbit(A)].update(raw)
 return sum(map(len,H.values())),sum(map(len,S.values())),len(S)
def series(A,E):
 p=[1]+[0]*E
 for k,v in enumerate(A[1:],1):
  if v:p=[sum(p[j-k*m]*comb(v+m-1,m) for m in range(j//k+1)) for j in range(E+1)]
 return p
def raw_count(k):
 E=k-2;R=[0,1]
 for b in range(2,E+2):R.append(series([2*r for r in R],b-1)[-1])
 return series([0]+[R[i]+R[i+1] for i in range(1,E+1)],E)[-1]
for d in range(3,13):
 R={k:exceptional(d,E,L) for k,(E,L) in skeletons(d).items()}
 high=sum(x[0] for x in R.values())
 tie=sum(w-c for k,(h,w,c) in R.items() if k in ('one_size3_chain','one_size3_fork','two_size2'))
 multi=sum(w-c for k,(h,w,c) in R.items() if k.startswith(('adjacent','nonadjacent')))
 assert (high,tie,multi)==(6,11,4)
 k=d+3
 print(k,2*d+3,'raw',raw_count(k),'deductions',d+2,high,tie,multi,'strict',raw_count(k)-k-20)
@lru_cache(None)
def trees(n):
 if n==1:return ['()']
 B=[(b,x) for b in range(1,n) for x in trees(b)]
 ans=[]
 def loop(sz,last,L):
  if not sz:ans.append('('+''.join(L)+')');return
  for i in range(last,len(B)):
   b,x=B[i]
   if b>sz:break
   loop(sz-b,i,L+[x])
 loop(n-1,0,[]);return ans
def decode(s):
 stack=[];edges=[];n=0
 for c in s:
  if c=='(':
   if stack:edges.append((stack[-1],n))
   stack.append(n);n+=1
  else:stack.pop()
 return n,edges
def binary(E,n,mask):return orient(E,[0]*n,((mask>>j)&1 for j in range(len(E))),[0]*n)
def ukey(E,n):
 A=[[] for i in range(n)]
 for a,b in E:A[a].append(b);A[b].append(a)
 def rec(v,p):return '('+''.join(sorted(rec(w,v) for w in A[v] if w!=p))+')'
 return min(rec(v,-1) for v in range(n))
n=9;d=3
U={}
for s in trees(n):
 _,E=decode(s);U.setdefault(ukey(E,n),E)
assert len(U)==47
C=defaultdict(set);W=set()
for E in U.values():
 for mask in range(1<<(n-1)):
  A=binary(E,n,mask); z=eligible(A)
  if z<d:continue
  H=orbit(A);C[z].add(H);W.update(normalized(A,d))
K=raw_count(6)
assert len(W)==K-(d+2)
assert len(C[d])==K-6-20
print('Exhaustive k=6 boundary control:',len(U),'underlying skeletons,',len(C[d]),'strict direct classes,',len(W),'feasible raw words')
