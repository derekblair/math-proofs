from itertools import combinations,permutations
from subprocess import check_output
from collections import defaultdict
from functools import cache
I=tuple([((x,y),)for x,y in combinations(range(5),2)]+
[((U[0],k),tuple(j for j in U[1:] if j!=k)) for z in range(5)
 for U in [[j for j in range(5) if j!=z]] for k in U[1:]])
idx={a:i for i,a in enumerate(I)}
ps=tuple(permutations(range(5)))
perm=tuple(tuple(idx[tuple(sorted(tuple(sorted((p[a],p[b])))for a,b in pairs))]
  for pairs in I) for p in ps)
def bits(v):
 while v:
  z=v&-v;v^=z;yield z.bit_length()-1
def conn(n,E,L):
 E=E+[(j,i)for j in L for i in [n,n+1]]
 N=n+2
 g=[0]*N
 for a,b in E:g[a]|=1<<b;g[b]|=1<<a
 for k in range(5):
  for rem in combinations(range(N),k):
   full=((1<<N)-1)^sum(1<<x for x in rem)
   seen=full&-full;todo=seen
   while todo:
    z=todo&-todo;todo^=z
    add=g[z.bit_length()-1]&full&~seen
    seen|=add;todo|=add
   if seen!=full:return False
 return True
def mat(n,E):
 L=list(range(n-5,n))
 if not conn(n,E,L):return None
 inp=' '.join(map(str,[len(E),*L,*L,*[x for e in E for x in e]]))
 raw=check_output(['./quintic-transfer-dump',str(n)],input=inp.encode())
 return tuple(tuple(map(int,l.split()))for l in raw.decode().splitlines())
cells={}
def add(n,E):
 M=mat(n,E)
 if M is not None:cells[M]=(n,E)
add(6,[(0,i)for i in range(1,6)]+[(i,i%5+1) for i in range(1,6)])
for lin in open('quintic-shared-three-all.txt'):
 L=list(map(int,lin.split()));add(8,list(zip(L[::2],L[1::2])))
for line in open('quintic-shared-five-matrices.txt'):
 W=list(map(int,line.split()))
 if len(W)!=666:continue
 T=tuple(tuple(W[41+25*i:66+25*i]) for i in range(25))
 cells[T]=(10,list(zip(W[1:41:2],W[2:41:2])))
M=tuple(cells);print('qualified matrix cell types',len(M),flush=True)
r=tuple(tuple(sum(1<<j for j in range(25) if m[i][j]) for i in range(25))for m in M)
c=tuple(tuple(sum(1<<i for i in range(25) if m[i][j]) for j in range(25))for m in M)
cap=((1<<25)-1)^((1<<10)-1)
def image(x,row):
 s=0
 for i in bits(x):s|=row[i]
 return s
@cache
def rename(x,p):
 return sum(1<<perm[p][i] for i in bits(x))
@cache
def inverse(x,p):
 return sum(1<<i for i in range(25) if x>>perm[p][i]&1)
F=[cap];Fidx={cap:0}
B=[cap];Bidx={cap:0};BG=defaultdict(set)
for f in F:
 for k in range(len(M)):
  post=image(f,r[k])
  for pi in range(120):
   ff=rename(post,pi)
   if ff not in Fidx:Fidx[ff]=len(F);F.append(ff)
for b in B:
 for k in range(len(M)):
  for pi in range(120):
   z=inverse(b,pi);bb=image(z,c[k]);BG[bb].add((k,pi,b,z))
   if bb not in Bidx:Bidx[bb]=len(B);B.append(bb)
print('supports',len(F),len(B),flush=True)
seen={}; cur=[]; steps=[];arcs=0
def dfs(f,b):
 global arcs
 node=(f,b)
 state=seen.get(node,0)
 if state==2:return False
 if state==1:
  C=cur.index(node)
  for z,(k,pi) in zip(cur[C:],steps[C:]):print(z,k,ps[pi],cells[M[k]])
  return True
 live=f&b
 if not live:return False
 seen[node]=1;cur.append(node)
 outs=[image(f,r[k])for k in range(len(M))]
 for k,pi,b2,z in BG[b]:
  out=outs[k]&z
  if live.bit_count()!=out.bit_count():continue
  if not all(sum(M[k][i][j] for j in bits(r[k][i]&out))==1 for i in bits(live)):continue
  arcs+=1;steps.append((k,pi))
  if dfs(rename(outs[k],pi),b2):return True
  steps.pop()
 cur.pop();seen[node]=2
 return False
for f in F:
 for b in B:
  if dfs(f,b):print('WITNESS');quit()
print('no cycle',len(seen),arcs)
