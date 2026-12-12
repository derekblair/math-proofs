"""Generate the shielded Petersen witness and its literal prescribed CDC."""
from collections import Counter
import json,sys
from pathlib import Path
# Exact code for independently constructing the small seed with signed contours.
from signed import materialize

def edges(C):
 return [tuple(sorted((a,b)))for P in C for a,b in zip(P,P[1:]+P[:1])]
def good(T,S,C):
 n=len(T)+1
 assert set(sum(T,()))==set(range(n))
 q={0}; r=[0]
 for a in r:
  for u,v in T:
   if v==a:u,v=v,u
   if u==a and v not in q:q.add(v);r.append(v)
 assert len(q)==n
 assert len(set(sum(S,[])))==sum(map(len,S))
 E=edges(S)+list(map(lambda e:tuple(sorted(e)),T))
 assert len(set(E))==len(E) and all(a!=b for a,b in E)
 assert Counter(sum(E,()))=={a:3 for a in range(n)}
 assert all(len(p)>=3 and len(p)==len(set(p))for p in C)
 assert all(p in C for p in S)
 assert Counter(edges(C))=={e:2 for e in E}

def seed():
 P={tuple(sorted(e))for i in range(5)for e in ((i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5))}
 X=(0,2,8); I=[v for v in range(10)if v not in X]
 T=[]; S=[]
 for x in X:
  B=[]
  for u,v in sorted(P):
   if x in (u,v):
    a=(v if x==u else u);l=sum(map(len,S))+len(B)
    T.append((9+I.index(a),l));B.append(l)
  S.append(B)
 T.extend((9+I.index(u),9+I.index(v))for u,v in sorted(P)if u in I and v in I)
 # Seed contour and signed leaf choices are literal and positively checked.
 from signed import signed
 o,h,_=signed(T,S)
 C=materialize(T,S,o,h);good(T,S,C)
 return T,S,C,P,X,I,(o,h)

def augment(T,S,C):
 n=16
 for v in range(9):
  j=next(j for j,P in enumerate(S)if v in P);P=S[j];i=P.index(v)
  a,b=P[i-1],P[(i+1)%len(P)]
  p=next(u if w==v else w for u,w in T if v in (u,w))
  y,z=n,n+1;n+=2
  # predecessor stays on v, successor moves to the new leaf y; tree uses z.
  M={a:v,b:y,p:z}
  new=[]
  for R in C:
   if v not in R:new.append(R);continue
   k=R.index(v); i1,i2=R[k-1],R[(k+1)%len(R)]
   new.append(R[:k]+[M[i1],M[i2]]+R[k+1:])
  S[j]=P[:i]+[v,y]+P[i+1:]
  C=new+[[v,y,z]]
  T=[e for e in T if v not in e]+[(p,z),(z,v),(z,y)]
  good(T,S,C)
 v=0;p=next(u if w==v else w for u,w in T if v in (u,w))
 G=list(range(n,n+4));B=list(range(n+4,n+8))
 a,b,c,d=G; e,f,g,h=B
 paths=iter(([v,d,c,b,a,p],[v,d,h,e,a,p]))
 N=[]
 for R in C:
  if v not in R or p not in R:N.append(R);continue
  pairs=list(zip(R,R[1:]+R[:1]))
  if (v,p)not in pairs and (p,v)not in pairs:N.append(R);continue
  path=next(paths)
  x,y=(v,p) if (v,p)in pairs else (p,v)
  if x==p:path=path[::-1]
  k=R.index(x);r=R[k:]+R[:k]
  assert r[:2]==[x,y]
  N.append(path+r[2:])
 faces=[B]+[[G[i],G[i+1],B[i+1],B[i]]for i in range(3)]
 T=[e for e in T if v not in e]+[(p,a),(d,v)]+list(zip(G,G[1:]))+list(zip(G,B))
 S=S+[B];C=N+faces
 assert len(T)==41 and list(map(len,S))==[6,6,6,4]
 good(T,S,C)
 order=sum(S,[])+[v for v in range(n+8)if all(v not in P for P in S)]
 def Bmap(P):return [order.index(v)for v in P]
 return [tuple(Bmap(e))for e in T],[Bmap(p)for p in S],[Bmap(p)for p in C]

if __name__=='__main__':
 T,S,C,P,X,I,seedchoice=seed()
 T,S,C=augment(T,S,C)
 good(T,S,C)
 print('seed contour:', seedchoice)
 print('shield literal: order=42, edges=63, cover=',len(C), 'circuits; prescriptions',list(map(len,S)))
 print(json.dumps(dict(tree=T,prescribed=S,cover=C),separators=(',',':')))
