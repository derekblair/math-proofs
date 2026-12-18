from random import Random
R=Random(60423)
def q(x):return ((x&3)==3)^((x&12)==12)^((x&48)==48)
def pol(x,y):return q(x^y)^q(x)^q(y)
def ch(b):return 1-2*b
for i in range(128):
 L=[0]
 basis=[]
 while len(L)<64:
  b=R.randrange(64)
  if b not in L:basis.append(b);L += [x^b for x in L]
 ell=[sum(q(basis[i]) for i in range(6) if x>>i&1)%2 for x in range(64)]
 F=[q(l)^e for l,e in zip(L,ell)]
 p=lambda x,y:F[x]^F[y]^F[x^y]
 for x in range(64):
  assert F[x]==sum(p(1<<i,1<<j) for i in range(6) for j in range(i+1,6) if (x>>i&1) and (x>>j&1))%2
 r=5+(i%2)
 S=[0,*[1<<i for i in range(r)],*R.sample([x for x in range(1<<r) if x.bit_count()>1],5)]
 A=set(R.sample(S,i%5))
 f0=int(0 in A)
 ellA=[f0^sum((int((1<<j) in A)^f0) for j in range(r) if x>>j&1)%2 for x in range(1<<r)]
 d={x:F[x]^int(x in A)^ellA[x] for x in S}
 assert all(d[x]==0 for x in [0,*[1<<i for i in range(r)]])
 assert {x for x in S if d[x]^F[x]^ellA[x]}==A
 phase=1 if sum(map(ch,F))>0 else -1
 v=next(v for v in range(64) if all(pol(L[v],L[b])==ell[b] for b in range(64)))
 assert phase==ch(q(L[v]))
 for u in range(64):
  a=sum(p(u,1<<i)<<i for i in range(6))
  f=phase*ch(F[u])*sum((1+int(x in A))*ch(F[x]^((a&x).bit_count()%2)) for x in S)
  y=L[u^v]
  g=ch(q(y))*sum((1+int(x in A))*ch(q(L[x])^pol(y,L[x])) for x in S)
  assert f==g
print('8192 exact marked Gram-phase controls')
