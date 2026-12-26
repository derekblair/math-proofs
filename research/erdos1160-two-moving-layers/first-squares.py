from itertools import product
def work(s):
 n=s+2
 M2=[t for t in __import__('itertools').combinations_with_replacement(range(n),2)]
 M3=[t for t in __import__('itertools').combinations_with_replacement(range(n),3)]
 ix2={t:i for i,t in enumerate(M2)}
 ix3={t:i for i,t in enumerate(M3)}
 def mul(x,y):
  out=0
  for i in range(n):
   for j in range(n):
    if (x>>i)&(y>>j)&1:out^=1<<ix2[tuple(sorted((i,j)))]
  return out
 V=[1<<i for i in range(n)]
 V[s],V[s+1]=1<<(s+1),(1<<s)^(1<<(s+1))
 def sigma(q):
  a=0
  for k,(i,j) in enumerate(M2):
   if q>>k&1:a^=mul(V[i],V[j])
  return a
 def prodl(i,q):
  a=0
  for k,(j,l) in enumerate(M2):
   if q>>k&1:a^=1<<ix3[tuple(sorted((i,j,l)))]
  return a
 def sql(q):
  a=0
  for k,(i,j) in enumerate(M2):
   if i!=j and q>>k&1:
    a^=(1<<ix3[tuple(sorted((i,i,j)))])^(1<<ix3[tuple(sorted((i,j,j)))])
  return a
 def rank(L):
  D={}
  for z in L:
   while z:
    i=z.bit_length()-1
    if i in D:z^=D[i]
    else:D[i]=z;break
  return len(D)
 stats={}
 for q in range(1,1<<len(M2)):
  r=sigma(q)
  if sigma(r)!=q^r:continue
  es=[sum(((q>>ix2[i,j])&1)<<i for i in range(s)) for j in (s,s+1)]
  cross=rank(es)
  pure=int(any(q>>ix2[i,j]&1 for i,j in ((s,s),(s,s+1),(s+1,s+1))))
  L=[prodl(i,x) for i in range(n) for x in (q,r)]
  dim=rank(L+[sql(q),sql(r)])-rank(L)
  stats.setdefault((cross,pure),set()).add(dim)
 print(s,sorted((k,list(v)) for k,v in stats.items()))
for s in range(3):work(s)
