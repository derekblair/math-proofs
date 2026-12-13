import json
from collections import Counter
import numpy as np
sol=json.load(open('c9-sharper-status.json'))
p=lambda d:(d-5)*(d-6)//2
q=lambda u,v: ((u&((u^v)-1)).bit_count()%2)
def run(s, id):
 from itertools import combinations,product

 V=s['V'];D=s['D'];A=s['A'];n=len(V); mw=692-2*s['a'];sp=[v.bit_count()%2 for v in V]
 halo=sorted({v^(1<<j) for v in V for j in range(8)}-set(V))
 side=[w.bit_count()%2 for w in halo]; adj=[[i for i,v in enumerate(V) if (v^w).bit_count()==1] for w in halo]
 fv=[None]*n;fv[0]=0
 while None in fv:
  for i,j,a in A:
   if (fv[i] is None)==(fv[j] is None):continue
   if fv[i] is None:i,j=j,i
   fv[j]=fv[i]^a^q(V[i],V[j])
 assert all(a==fv[i]^fv[j]^q(V[i],V[j]) for i,j,a in A)
 shapes=[]
 for F in range(1<<n):
  fn=[d if not(F>>i&1) else 8-d for i,d in enumerate(D)]
  for i,j,a in A:
   if F>>i&1:fn[j]+=(1-2*a)*(1-2*(F>>j&1))
   if F>>j&1:fn[i]+=(1-2*a)*(1-2*(F>>i&1))
  mm=mw+sum(8-2*d for i,d in enumerate(D) if F>>i&1)+2*sum(2*a-1 for i,j,a in A if F>>i&1 and F>>j&1)
  m1=(2048-3*mm)//2
  shapes.append((F,mm,[m1-sum(p(d) for i,d in enumerate(fn) if sp[i]==k) for k in [0,1]]))
 vv=[np.array([(F>>i)&1 for F,_,_ in shapes]) for i in range(n)]
 minima=np.array([(m-674)//2 for _,m,_ in shapes])
 caps=np.array([x for _,_,x in shapes],dtype=np.int16).T
 Ds=[[] for w in halo]
 for j,w in enumerate(halo):
  for s0 in (0,1):
   e=[q(V[i],w)^fv[i]^s0 for i in adj[j]]
   plus=sum(((1-2*a)*vv[i] for i,a in zip(adj[j],e)),np.zeros(len(shapes),dtype=np.int16))
   for d in range(sum(e),8-len(e)+sum(e)+1):
    ps=plus+d
    if (ps<minima).any() or (ps>8).any():continue
    p2=((ps-5)*(ps-6))//2
    if (p2>caps[side[j]]).any():continue
    Ds[j].append((s0,d,p2,e))
 changed=True
 need=[D[i]-sum(a for u,v,a in A if i in (u,v)) for i in range(n)]
 while changed:
  changed=False
  if any(not d for d in Ds):return None
  mm=[np.minimum.reduce([x[2] for x in ds]) for ds in Ds]
  buf=[sum((p for j,p in enumerate(mm) if side[j]==k),np.zeros(len(shapes),dtype=np.int16)) for k in (0,1)]
  if any((p>q).any() for p,q in zip(buf,caps)):return None
  dmin=[];dmax=[]
  for i in range(n):
   opts=[[o[3][adj[j].index(i)] for o in ds] for j,ds in enumerate(Ds) if i in adj[j]]
   dmin.append(sum(min(x) for x in opts));dmax.append(sum(max(x) for x in opts))
   if not dmin[i]<=need[i]<=dmax[i]:return None
  for j,ds in enumerate(Ds):
   n1=[]
   maxp=caps[side[j]]-buf[side[j]]+mm[j]
   d0=[min(o[3][k] for o in ds) for k in range(len(adj[j]))];d1=[max(o[3][k] for o in ds) for k in range(len(adj[j]))]
   for opt in ds:
    if (opt[2]>maxp).any():continue
    if any(dmin[i]-d0[k]+opt[3][k]>need[i] or dmax[i]-d1[k]+opt[3][k]<need[i] for k,i in enumerate(adj[j])):continue
    n1.append(opt)
   if len(ds)>len(n1):changed=True;Ds[j]=n1
 # Each option explicitly fixes the halo spin and its original degree.
 indices=[[None]*len(ds) for ds in Ds]; cnt=0
 for sub in indices:
  for i in range(len(sub)):sub[i]=cnt;cnt+=1
 ar=[];ac=[];vv=[];lb=[];ub=[]
 def row(coefs,lo,hi):
  if not coefs and lo<=0<=hi:return
  ii=len(lb);lb.append(lo);ub.append(hi)
  for c,a in coefs:
   if a:ar.append(ii);ac.append(c);vv.append(a)
 for ids in indices:row([(c,1) for c in ids],1,1)
 for i,num in enumerate(need):
  cf=[]
  for j,w in enumerate(halo):
   if i in adj[j]:cf.extend((c,opt[3][adj[j].index(i)]) for c,opt in zip(indices[j],Ds[j]))
  row(cf,num,num)
 for k in [0,1]:
  seen=set()
  for ii,limit in enumerate(caps[k]):
   cf=tuple((c,int(opt[2][ii])) for j,w in enumerate(halo) if side[j]==k for c,opt in zip(indices[j],Ds[j]) if opt[2][ii])
   key=cf,int(limit)
   if key not in seen:row(cf,-np.inf,int(limit));seen.add(key)
 hn={w:j for j,w in enumerate(halo)}
 vs={v:fv[i] for i,v in enumerate(V)}
 redges={tuple(sorted((f>>8,f&255))) for f in s['R']}
 squares=set()
 for u,v in redges:
  axis=u^v
  for j in range(8):
   b=1<<j
   if b==axis:continue
   squares.add(tuple(sorted((u,v,u^b,v^b))))
 for H in squares:
  hh=[z for z in H if z not in vs];edges=[(u,v) for u,v in combinations(H,2) if (u^v).bit_count()==1]
  for r in product(range(2),repeat=len(hh)):
   dc=dict(vs)|dict(zip(hh,r))
   if all(q(u,v)^dc[u]^dc[v]^int((u,v) in redges) for u,v in edges):
    cf=[(c,1) for w,spin in zip(hh,r) for c,op in zip(indices[hn[w]],Ds[hn[w]]) if op[0]==spin]
    row(cf,-np.inf,len(hh)-1)
 rows=[[] for _ in lb]
 for a,c,v in zip(ar,ac,vv):rows[a].append((c,v))
 with open(f'halo-input/{id}.txt','w') as ff:
  print(cnt,len(lb),file=ff)
  for lo,hi,cs in zip(lb,ub,rows):
   print(int(lo) if lo!=-np.inf else -100000,int(hi) if hi!=np.inf else 100000,len(cs),*(v for cv in cs for v in cv),file=ff)
 return cnt,len(lb)
if __name__=="__main__":
 from pathlib import Path
 Path("halo-input").mkdir(exist_ok=True)
 out=[run(s,i) for i,s in enumerate(sol)]
 assert len(out)==56
 print("exact halo model, profiles",len(out),"ranges",min(out),max(out))
