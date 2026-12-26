from itertools import combinations
from subprocess import check_output
def states():
 a=[((x,y),) for x,y in combinations(range(5),2)]
 for z in range(5):
  U=[j for j in range(5) if j!=z]
  for k in U[1:]:
   v=[j for j in U[1:] if j!=k]
   a.append(((U[0],k),tuple(v)))
 return a
I=states()
def brute(n,E,L,R):
 T=[[0]*25 for _ in I]
 for m in range(1<<len(E)):
  D=[0]*n;e=[]
  for k,(a,b) in enumerate(E):
   if m>>k&1:e.append((a,b));D[a]+=1;D[b]+=1
  if max(D)>2:continue
  for i,p in enumerate(I):
   d=list(D)
   for a,b in p:d[L[a]]+=1;d[L[b]]+=1
   if not all(x in (1,2) for x in d):continue
   wanted={k for k,v in enumerate(R) if d[v]==1}
   if len(wanted) not in (2,4) or len(wanted)!=d.count(1):continue
   graph=[set() for _ in range(n+5+2*len(p))]
   def edge(a,b):graph[a].add(b);graph[b].add(a)
   for a,b in e:edge(a,b)
   for k,(a,b) in enumerate(p):
    u=n+5+2*k
    edge(L[a],u);edge(u,u+1);edge(u+1,L[b])
   for r in wanted:edge(R[r],n+r)
   comp=[];seen=set()
   for j in range(n):
    if j in seen:continue
    W={j}; todo=[j]
    for a in todo:
     for b in graph[a]:
      if b not in W:W.add(b);todo.append(b)
    seen|=W
    end=tuple(sorted(x-n for x in W if n<=x<n+5))
    if len(end)!=2:break
    comp.append(end)
   else:
    out=tuple(sorted(comp));j=I.index(out)
    T[i][j]=min(2,T[i][j]+1)
 return T

def test(n,E,L,R):
 inp=' '.join(map(str,[len(E),*L,*R,*[x for e in E for x in e]]))
 out=check_output(['./quintic-transfer-dump',str(n)],input=inp.encode())
 C=[list(map(int,l.split())) for l in out.decode().splitlines()]
 assert C==brute(n,E,L,R),(n,E,L,R)

test(6,[(i,5) for i in range(5)]+[(i,(i+1)%5) for i in range(5)],list(range(5)),list(range(5)))
test(6,[(0,1),(0,2),(0,3),(0,5),(1,2),(1,5),(2,4),(3,4),(3,5),(4,5)],list(range(5)),list(range(1,6)))
for n,file in ((8,'three'),(10,'five')):
 line=list(map(int,open(f'./quintic-shared-{file}-dead.txt').readline().split()))
 E=list(zip(line[5::2],line[6::2]));L=list(range(n-5,n))
 test(n,E,L,L)
print('four independent full 25-by-25 matrix checks')
