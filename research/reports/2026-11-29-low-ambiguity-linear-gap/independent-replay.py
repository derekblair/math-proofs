"""Independent low-count automata exhaustive replay, no dependencies."""
from itertools import product
from collections import deque
from random import Random

def bits(x):
 while x:
  z=x&-x;x^=z;yield z.bit_length()-1

def reach(fn,start):
 w={start:()};q=[start]
 for x in q:
  for i,y in enumerate(fn(x)):
   if y not in w:w[y]=w[x]+(i,);q.append(y)
 return w

def upper(M,u,v):
 d=len(u);A=sum(1<<i for i,x in enumerate(u)if x);B=sum(1<<i for i,x in enumerate(v)if x)
 def support(s,c):
  return sum(1<<j for j in range(d) if any(c[i][j]for i in bits(s)))
 def post(s):return [support(s,c) for c in M]
 def pre(s):return [sum(1<<i for i in range(d)if any(c[i][j] for j in bits(s)))for c in M]
 F=reach(post,A);G=reach(pre,B)
 seen={};cur=[];letters=[]
 def dfs(R,S):
  q=(R,S)
  if seen.get(q)==2:return None
  if seen.get(q)==1:
   i=cur.index(q)
   return F[R],tuple(letters[i:]),G[S][::-1]
  act=R&S
  if not act:return None
  seen[q]=1;cur.append(q)
  for T in G:
   if not T:continue
   for a,c in enumerate(M):
    if pre(T)[a]!=S:continue
    R2=post(R)[a];act2=R2&T
    if act.bit_count()!=act2.bit_count():continue
    if not all(sum(c[i][j]for j in bits(act2))==1 for i in bits(act)):continue
    letters.append(a);ans=dfs(R2,T)
    if ans:return ans
    letters.pop()
  cur.pop();seen[q]=2
 for R,S in product(F,G):
  w=dfs(R,S)
  if w:return w

def mul(x,c,K=None):
 y=tuple(sum(x[i]*row for i,row in enumerate(col))for col in zip(*c))
 return y if K is None else tuple(min(K+1,i) for i in y)
def value(x,y):return sum(i*j for i,j in zip(x,y))
def count(M,u,v,w):
 for a in w:u=mul(u,M[a])
 return value(u,v)

def threshold(M,u,v,K):
 x=tuple(min(K+1,i)for i in u)
 F=list(reach(lambda q:[mul(q,c,K)for c in M],x))
 use={q for q in F if 0<value(q,v)<=K}
 R={q:tuple(mul(q,c,K)for c in M)for q in F}
 while True:
  n=use | {q for q in F if any(w in use for w in R[q])}
  if n==use:break
  use=n
 W={}
 def cycle(q):
  p=W.get(q,0)
  if p:return p==1
  W[q]=1
  if any(cycle(r)for r in R[q]if r in use):return True
  W[q]=2
  return False
 return any(cycle(q)for q in use)

def check(M,u,v,full=False):
 l=upper(M,u,v)
 if l:
  x,y,z=l
  d=len(u);assert y
  h=[count(M,u,v,x+y*k+z)for k in range(9)]
  assert all(t>0 for t in h)
  # With up to 3 states, 6 covers every possible permutation period.
  assert h[0]==h[6]
  bound=max(h[:6])
  if bound<=100:assert threshold(M,u,v,bound)
 else:
  assert not threshold(M,u,v,4)
 return bool(l)

M=tuple(tuple(m[i:i+2]for i in (0,2))for m in product(range(2),repeat=4))
supports=((1,0),(0,1),(1,1));c=0;yes=0
for a,b in product(M,repeat=2):
 for u,v in product(supports,repeat=2):c+=1;yes+=check((a,b),u,v)
random=Random(678114);p=0
for _ in range(140):
 N=tuple(tuple(tuple(random.randrange(3)for i in range(3))for j in range(3))for k in range(2))
 u=tuple(random.randrange(1,4)for i in range(3));v=tuple(random.randrange(1,4)for i in range(3))
 p+=check(N,u,v)
print(c,'exhaustive binary 2-state models,',yes,'yes;',140,'weighted random models,',p,'yes')
