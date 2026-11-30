from old_solve import Model, Basis, bits
from itertools import product
from functools import cache
from collections import Counter
M=Model(3,5000000,0);D=Basis(M,"all3")
M.hasPeriod=lambda *args:False
for i in range(3):D.add(M.leaf(i))
q=0
while q<len(D.hist):
 a=D.hist[q]
 if a in D.active:
  for b in D.hist[:q+1]:
   if b in D.active:D.add(M.fork(a,b,4,"proper<=3"))
 q+=1
M.emit(("closed all 3",len(D.active)))
FS=[sorted([q for q in D.active if q.marks==(1<<n)-1],key=lambda s:(s.loads,s.cuts))for n in (1,2,3)]
print(list(map(len,FS)),flush=True)
def embed(x,s,k):
 h,l=divmod(x,4)
 cs=((h&1)*2+(l&1),(h>>1)*2+(l>>1))
 cs=(*cs,1^cs[0]^cs[1])
 a=0
 for i,lab in enumerate(s):
  r=cs[i]
  a|=((0,k, (2 if k==1 else 1), (k^(2 if k==1 else 1)))[r])<<(2*lab)
 return a
def cuts(st,s):
 for j in range(1,32):
  z=sum(1<<i for i,w in enumerate(s)if j>>w&1)
  yield (0,1) if z==0 else (1,0) if z==7 else st.cuts[z-1] if z<4 else st.cuts[(7^z)-1][::-1]
@cache
def emb(s,k):
 return [(tuple(embed(x,s,k)for x in bits(st.loads)),tuple(cuts(st,s)),st.tree) for st in FS[len(s)-1]]
def incidences(i=1,n=6,old=()):
 if i==8:
  if n==0:yield old
 else:
  for c in range(min(n,3)+1):yield from incidences(i+1,n-c,old+(c,))
def canon(c):
 ix=(0,1,2)
 from itertools import permutations
 for p in permutations(ix):
  z=[0]*7
  for i in range(1,8):
   q=sum(1<<p[k] for k in ix if i>>k&1)
   z[q-1]=c[i-1]
  if tuple(z)<c:return False
 return True
N=Counter()
for r in incidences():
 if not canon(r):continue
 a=[s for z,c in enumerate(r,1)for s in [z]*c]
 I=tuple(tuple(i for i,j in enumerate(a)if j>>k&1)for k in range(3))
 if not all(0<len(s)<=3 for s in I):continue
 F,G,H=[emb(s,k)for k,s in enumerate(I,1)]
 low=[[[0]*5 for k in range(2)] for j in range(31)]
 ls={}
 for s,(zz,cc,_) in enumerate(H):
  for z in zz:ls[z]=ls.get(z,0)|(1<<s)
  for j,cp in enumerate(cc):
   for k,v in enumerate(cp):
    for p in range(v+1,5):low[j][k][p]|=1<<s
 crows=(1<<len(H))-1
 good=bad=0
 for f,fc,ft in F:
  for g,gc,gt in G:
   cx=crows
   for j,(x,y) in enumerate(zip(fc,gc)):
    cx&=~(low[j][0][max(0,4-x[0]-y[0])]|low[j][1][max(0,4-x[1]-y[1])])
    if not cx:break
   if not cx:continue
   good+=cx.bit_count()
   for x,y in product(f,g):
    cx&=~ls.get(x^y,0)
    if not cx:break
   if cx:print('NOFLOW',r,I,(ft,gt,H[next(bits(cx))]),flush=True);quit()
 N[tuple(sorted(map(len,I)))]+=1
 print('pass',r,tuple(map(len,I)),good,flush=True)
print('COMPLETE',N,flush=True)
