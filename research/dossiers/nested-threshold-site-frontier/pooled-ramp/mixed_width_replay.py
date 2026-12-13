from itertools import combinations
from random import Random
F=257
sites={}; index={}
def add(pair,n):
 for k in range(n):
  x=len(sites)+1
  sites[x]=pair; index[pair,k]=x
for i,s in enumerate((27,27,27,28)): add((i,),s)
for ij,n in zip(combinations(range(4),2),(4,4,3,4,3,3)): add(ij,n)
small={(index[(i,3),0],3) for i in range(3)}
def vector(x,i,low):
 a=i+1
 p=[pow(x,k,F) for k in range(39)]
 q=p[:9]
 if low: return [0]*39+[(-a*z)%F for z in q]+q
 return [[(-a*z)%F for z in p]+q+[0]*9,[(-a*a*z)%F for z in p]+[0]*9+q]
def rank(rows):
 B={}
 for a in rows:
  v=a[:]
  for j,n in enumerate(v):
   if not n: continue
   if j in B:
    w=B[j]
    for k in range(j,57): v[k]=(v[k]-n*w[k])%F
   else:
    inv=pow(n,-1,F)
    B[j]=[(x*inv)%F for x in v]; break
 return len(B)
rng=Random(12); count=0
for g in [(i,) for i in range(4)]+list(combinations(range(4),2)):
 xs=[x for x,ds in sites.items() if set(ds)-set(g)]
 er=63 if len(g)==1 else 28
 mandatory=[x for x,i in small if i not in g and all(j in g or j==i for j in sites[x])]
 for k in range(12):
  use=mandatory+rng.sample([x for x in xs if x not in mandatory],len(xs)-er-len(mandatory))
  rows=[]
  for x in use:
   for i in set(sites[x])-set(g):
    if (x,i) in small: rows.append(vector(x,i,True))
    else: rows.extend(vector(x,i,False))
  assert rank(rows)==57, (g,k)
  count+=1
print('verified full row span under',count,'GF257 exposure complements; widths',151*2-len(small))
