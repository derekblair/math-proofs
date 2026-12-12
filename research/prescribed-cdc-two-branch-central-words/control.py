from itertools import product
def bridge(a,b,n):
 if n==0:return [a] if a==b else None
 if n==1:return [a,b] if a!=b else None
 for c in (1,2,3):
  if c==a:continue
  if p:=bridge(c,b,n-1):return [a]+p
def kpath(e,n):
 assert n>=2
 a,b=(c for c in (1,2,3) if c!=e)
 return [e]+[a if k%2==0 else b for k in range(n-1)]+[e]
def load(trunk,labels):
 z=[0]*6
 assert len(trunk)==len(labels)+1
 for a,b,l in zip(trunk,trunk[1:],labels):
  assert a!=b
  z[l]^=a^b
 return z
for n in range(2,13):
 for a,b in product(range(1,4),repeat=2):
  assert bridge(a,b,n) and load(bridge(a,b,n),[0]*n)==[a^b,0,0,0,0,0]
for n,m,k in product(range(2,10),range(2,10),range(1,10)):
 a,b,c=kpath(1,n),bridge(1,2,k),kpath(2,m)
 L=[0]+[2]*(n-2)+[1]+[4]*k+[1]+[3]*(m-2)+[0]
 bands=set()
 for x,y in product(range(2),repeat=2):
  a1=[d^(1 if x and d!=1 else 0) for d in a]
  c1=[d^(2 if y and d!=2 else 0) for d in c]
  z=load(a1+b[1:]+c1[1:],L);bands.add(tuple(z))
 assert len(bands)==4 and len({(z[0]^z[1],z[2:]) for z in bands})==1
sharp='0010112122323343445455'
assert len(sharp)==22 and set(sharp)==set('012345')
assert all(len(set(sharp[i:i+3]))>1 for i in range(len(sharp)-2))
assert not any(a!=b and {a,b}=={c,d} for i,a in enumerate(sharp) for j,b in enumerate(sharp) if j>i
  for k,c in enumerate(sharp) if k>=j+2 for t,d in enumerate(sharp) if t>k)
print('exact run compression, 576 independent interval direction controls, and sharp analytic 22-letter word passed')
