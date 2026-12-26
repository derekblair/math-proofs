from itertools import product
from math import comb
def count_bits(w,t):
 # A state uses pending leading-ones and two separate optional markers:
 # first chosen rank, and greatest rank strictly after first so far.
 D={(0,None,None):1}
 accepted=0
 for b in w:
  E={}
  for (p,x,H),v in D.items():
   def add(k):E[k]=E.get(k,0)+v
   if b and p<t-2:
    add((p+1,x,H));continue
   k=p+b
   if x is None:
    add((0,None,None))
    add((0,k,None))
   else:
    if H is None or max(x,k)>=H: accepted+=v
    add((0,x,k if H is None else max(H,k)))
  D=E
 return accepted

def parse(w,t):
 P=[];st=0
 while st<len(w):
  j=st
  while j<min(len(w),st+t-1) and w[j]:j+=1
  if j-st==t-1:P.append(t-1);st=j
  elif j==len(w):break
  else:P.append(j-st);st=j+1
 return P

def score(P):
 return sum(all(z<=max(P[i],P[j]) for z in P[i+1:j])
   for i in range(len(P)) for j in range(i+1,len(P)))

def recur(P,t):
 if t==1:return comb(len(P),2)
 b=[[]];k=0
 for x in P:
  if x==t-1:k+=1;b.append([])
  else:b[-1].append(x)
 return k*(len(P)-k)+comb(k,2)+sum(recur(w,t-1) for w in b)

for t in range(2,7):
 lim=16 if t==4 else 13
 checked=0;largest=-1
 for n in range(lim+1):
  for w in product(range(2),repeat=n):
   P=parse(w,t); c=count_bits(w,t)
   assert c==score(P)==recur(P,t)
   assert (c>0)==(len(P)>=2)
   assert c<=comb(n,2)
   if c==0:largest=max(largest,n)
   checked+=1
 assert largest==2*t-3
 print(t,lim,checked,largest,flush=True)
