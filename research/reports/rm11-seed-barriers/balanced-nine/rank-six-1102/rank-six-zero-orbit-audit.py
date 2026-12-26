from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import re
p=Path(__file__).parent
B=(0,1,2,4,8,16,32)
GL=[(0,a,b,a^b) for a,b in product(range(1,4),repeat=2) if a!=b]
def canonical(x,y,u,v,flag):
 E=(x,y); S=(u,v)
 c=[sum((not(e.bit_count()&1))<<j for j,e in enumerate(E))]
 c += [sum((e>>i&1)<<j for j,e in enumerate(E)) for i in range(6)]
 c += [1,2]
 s=int(u<0)+2*int(v<0)
 keys=[]
 for g in GL:
  im=[2*g[t]+f for t,f in zip(c,flag)]
  keys.append((tuple(im.count(i) for i in range(8))+(g[s],),tuple(sorted(range(9),key=im.__getitem__))))
 return min(keys)
def validate(a,b,pi,sigma):
 P=B+tuple(a[:2]); A=(1,)*7+tuple(a[2:4]); fa,va=a[-2:]
 Q=B+tuple(b[:2]); C=(1,)*7+tuple(b[2:4]); fb,vb=b[-2:]
 image=dict(zip(pi,sigma));z=Q[image[0]]
 L=[Q[image[j+1]]^z for j in range(6)]
 span={0}
 for l in L:
  assert l not in span
  span|={q^l for q in span}
 g=A[0]*C[image[0]]
 h=[A[j+1]*C[image[j+1]]*g for j in range(6)]
 for i,x in enumerate(P):
  y=z;s=g
  for j in range(6):
   if x>>j&1:y^=L[j];s*=h[j]
  assert y==Q[image[i]] and s*A[i]==C[image[i]]
  assert (fa^((x&va).bit_count()%2))==(fb^((y&vb).bit_count()%2))
def run(l,j):
 f=p/'replay'/('-'.join(map(str,l))+f'.{j}.out')
 if not f.is_file():return False
 h=f.read_text()
 assert h.startswith(f'k={l[0]} paired={j} ')
 A=re.findall(r'^p=([0-9]+) capacity=([0-9]+) means=([0-9]+)$',h,re.M)
 assert [int(k) for k,_,_ in A]==list(range(j,2)),(f,h)
 return all(int(n)==0 for _,_,n in A) and not re.search(r'^live ',h,re.M)
D=defaultdict(list)
for l in (p/'zero.manifest').read_text().splitlines():
 t=tuple(map(int,l.split()[1:]))
 k,x,y,u,v,w,f,mask=t
 flag=[f^((p&mask).bit_count()%2) for p in B+(x,y)]
 c,i=canonical(x,y,u,v,flag)
 key=(k,w)+c
 if D[key]:validate(t[1:],D[key][0][0][1:],i,D[key][0][1])
 D[key].append((t,i))
assert len({t for L in D.values() for t,_ in L})==107
print('classes per k',sorted(Counter(key[0] for key in D).items()))
Z=Counter()
for key,L in sorted(D.items()):
 options={j:next((t for t,_ in L if run(t,j)),None) for j in (0,1)}
 for j,t in options.items():
  if t is not None:Z[(key[0],j)]+=1
 if all(t is not None for t in options.values()):Z[(key[0],2)]+=1
 print(key,len(L),options)
print('terminal orbit counts by local k and occupied pair j (2 means both)',sorted(Z.items()))

controls=0
for k in range(6,18,2):
 for neg in range(((k-2)//2)%2,k+1,2):
  for phase in (0,1):
   assert (phase+neg//2)%2 == ((1-phase)+(k-neg)//2)%2
   controls+=1
print('phase flag sign-conjugation controls',controls)
