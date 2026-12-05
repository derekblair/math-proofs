from itertools import product
from pathlib import Path
def det(a):x,y,z,w=a;return (x*w-y*z)%3
def comp(a,b):return tuple(sum(a[2*i+k]*b[2*k+j]for k in range(2))%3 for i in range(2)for j in range(2))
V=list(product(range(3),repeat=2))
A=[r for r in product(range(3),repeat=4) if det(r)]
def pl(a):return ((a[0]+1)%3,a[1],a[2],(a[3]+1)%3)
U={a for a in A if det(pl(a))}
valid=sorted(U)
def vact(a,x):return tuple(sum(a[2*i+k]*x[k]for k in range(2))%3 for i in range(2))
add=lambda x,y:tuple((a+b)%3 for a,b in zip(x,y))
minus=lambda x,y:tuple((a-b)%3 for a,b in zip(x,y))
L=Path('linear_cross');L.mkdir(exist_ok=True)
idx=0
while U:
 a=min(U)
 C={b for b in valid if any(comp(p,a)==comp(b,p)for p in A)}
 assert a in C and C<=U
 U-=C
 T=sorted((V.index(minus(y,vact(a,x))),V.index(x),V.index(y),V.index(add(x,y)))for x,y in product(V,repeat=2))
 (L/f'F3-{idx}.TD').write_text(''.join(' '.join(map(str,t[1:]))+'\n'for t in T))
 print(idx,'F3^2',a,len(C));idx+=1
for a in (1,4,7):
 T=sorted(((y-a*x)%9,x,y,(x+y)%9)for x,y in product(range(9),repeat=2))
 (L/f'Z9-{a}.TD').write_text(''.join(' '.join(map(str,t[1:]))+'\n'for t in T))
 print(idx,'Z9',a);idx+=1
