"""Independent variation-space rank and all-H parity controls."""
from itertools import product

def rank(xs):
 r={}
 for x in xs:
  while x and x.bit_length() in r:x^=r[x.bit_length()]
  if x:r[x.bit_length()]=x
 return len(r)

def support(pattern):
 return [[i for i,s in enumerate(pattern) if s>>j&1] for j in range(3)]

def varspace(S,dirs):
 return [d<<2*i ^ d<<2*P[0] for P,d in zip(S,dirs) for i in P[1:]]

sizes={}
for n in range(1,8):
 for pattern in product((3,5,6,7),repeat=n):
  S=support(pattern)
  if any(not x for x in S):continue
  d=rank(varspace(S,(1,2,3)))
  assert d==2*n-(2 if 7 in pattern else 3)
  sizes[n]=sizes.get(n,0)+1

def coeff(u,v,z):
 return int(z in (u,u^v))
def obstruction(z,pattern,i,dirs):
 return sum(coeff(dirs[i],dirs[(p^(1<<i)).bit_length()-1],z>>(2*k)&3)
            for k,p in enumerate(pattern) if p>>i&1)&1

count=0
for n in range(2,6):
 for pattern in product((3,5,6),repeat=n):
  S=support(pattern)
  if any(not x for x in S):continue
  possible=[]
  for i,d in enumerate((1,2,3)):
   possible.append([sum(d<<(2*j) for j,t in zip(S[i],b) if t)
                  for b in product((0,1),repeat=len(S[i])) if sum(b)&1])
  for a,b,c in product(*possible):
   z=a^b^c
   x=[obstruction(z,pattern,i,(2,3,1)) for i in range(3)]
   y=[obstruction(z,pattern,i,(3,1,2)) for i in range(3)]
   assert x==[x[0]]*3 and y==[y[0]]*3 and x[0]^y[0]==1
   count+=1
print('exact ranks by k',sorted(sizes.items()),'all-H literal odd-base triples',count)
