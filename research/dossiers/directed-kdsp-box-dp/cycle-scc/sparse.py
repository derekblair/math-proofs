from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from fractions import Fraction as F
from math import lcm
from heapq import heappush, heappop
import json

def model(R, overlap=None, connectors=True, fixed=True, clipped=False, choice=None):
 I=4; N=8*R+16
 def X(i,t): return 8*t+2*(i%4)
 def Y(i,t): return X(i,t)+1
 def S(i): return 8*R+2*i
 def T(i): return S(i)+1
 W={}; eq=[]; le=[]; b=[]
 def arc(u,v,i):W.setdefault((u,v),set()).add(i)
 for i in range(I):
  path=sum(([X(i,t),Y(i-1,t)] for t in range(R)),[]) 
  if i%2: path=path[::-1]
  head,tail=S(i),T(i)
  if clipped:
   head,tail=8*R+8+2*i,8*R+9+2*i
   path=[path[0],head,*path[1:-1],tail,path[-1]]
  p=[S(i),*path,T(i)]
  for u,v in zip(p,p[1:]):arc(u,v,i)
  fwd,back=choice if choice is not None else (2,1)
  kept={X(i-1,fwd),Y(i,fwd+2),X(i-1,back),Y(i,back+2)}
  for t in range(R):
   for z in (X(i-1,t),Y(i,t)):
    h,g=(head,tail) if z in kept else (S(i),T(i))
    arc(h,z,i);arc(z,g,i)
  if connectors:
   arc(X(i-1,fwd),Y(i,fwd+2),i)
   arc(Y(i,back+2),X(i-1,back),i)
 def pot(i,u):return i*N+u
 def diff(i,z):return {pot(i,z):(-1)**i,pot((i+1)%4,z):-(-1)**i}
 for num,((u,v),O) in enumerate(W.items()):
  for i in range(I):
   row={pot(i,v):1,pot(i,u):-1,I*N+num:-1}
   if i in O:eq.append(row)
   else:le.append(row);b.append(-1)
 def cmp(i,u,v):
  row=diff(i,u)
  for k,x in diff(i,v).items():row[k]=row.get(k,0)-x
  le.append(row);b.append(-1)
 for i in range(I):
  for t in range(R):cmp(i,Y(i,t),X(i,t))
 if overlap is not None:
  for t,i in enumerate(overlap):
   if i>=0:cmp(i,Y(i,t+1),X(i,t))
 if fixed:
  for t in range(R):
   for i in range(I):
    for z,y in ((X(i,t),False),(Y(i,t),True)):
     # Exact signed-port trial; all feasibility claims later independently checked.
     val=8*t+2*((-1)**t)+(1 if not y else -1) if i%2==0 else 8*t-2*((-1)**t)+(1 if not y else -1)
     row=diff(i,z);le.extend([row,{j:-v for j,v in row.items()}]);b.extend([val,-val])
 V=I*N+len(W)
 def sparse(rows):
  q=[(i,j,k) for i,row in enumerate(rows) for j,k in row.items() if k]
  if not q:return csr_matrix((len(rows),V))
  ii,jj,ss=zip(*q)
  return csr_matrix((ss,(ii,jj)),shape=(len(rows),V))
 bounds=[(None,None)]*(I*N)+[(1,None)]*len(W)
 result=linprog([0]*(I*N)+[1]*len(W),A_eq=sparse(eq),b_eq=[0]*len(eq),A_ub=sparse(le),b_ub=b,bounds=bounds,method='highs')
 if result.status != 0:return result.status,None
 a=[F(float(v)).limit_denominator(100000) for v in result.x]
 assert all(sum(k*a[j] for j,k in row.items())==0 for row in eq)
 assert all(sum(k*a[j] for j,k in row.items())<=z for row,z in zip(le,b))
 assert all(x>=1 for x in a[I*N:])
 Q=lcm(*(x.denominator for x in a))
 wt=[int(Q*x) for x in a[I*N:]]
 E=[[u,v,w,list(sorted(O))] for ((u,v),O),w in zip(W.items(),wt)]
 def dijkstra(s,reverse=False):
  d={s:0}; Q=[(0,s)]; adj=[[] for _ in range(N)]
  for u,v,w,_ in E:
   if reverse:u,v=v,u
   adj[u].append((v,w))
  while Q:
   dc,u=heappop(Q)
   if d.get(u)!=dc:continue
   for v,w in adj[u]:
    du=dc+w
    if du<d.get(v,1<<120):d[v]=du;heappush(Q,(du,v))
  return d
 for i in range(I):
  d=dijkstra(S(i));e=dijkstra(T(i),True); L=d[T(i)]
  assert all((i in O)==(d.get(u,1<<120)+w+e.get(v,1<<120)==L) for u,v,w,O in E)
 return 0,{'R':R,'overlap':overlap,'edges':E,'largest_weight':max(wt)}

if __name__=='__main__':
 for R in range(6,11):
  for a in range(1,R-3):
   for b in range(1,R-3):
    if a==b:continue
    code,p=model(R,tuple(t%4 for t in range(R-1)),True,False,True,(a,b))
    if code==0:
     p['choice']=[a,b];print('FOUND',R,a,b,p['largest_weight'],flush=True)
     open('clipped-strong.json','w').write(json.dumps(p));quit()
  print('No result at',R,flush=True)
