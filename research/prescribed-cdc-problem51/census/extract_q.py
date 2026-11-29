import fitz,math,json
from collections import Counter
D=fitz.open('hoch.pdf')[8].get_drawings()
P=[]
for q in D:
 r=q['rect']
 if q['type']!='fs': continue
 p=(0.5*(r.x0+r.x1),0.5*(r.y0+r.y1))
 if all(math.dist(p,x)>2 for x in P):P.append(p)
E={};mx=0
def n(p):
 return min(range(len(P)),key=lambda i:math.dist(p,P[i]))
for q in D:
 if q['type']!='s':continue
 for it in q['items']:
  if it[0]!='l':continue
  u,v=map(n,it[1:]); d=max(math.dist(a,P[i]) for a,i in zip(it[1:],(u,v)))
  if d>10:continue
  if u==v:continue
  mx=max(mx,d);E[tuple(sorted((u,v)))]=q['dashes']!='[] 0'
C=Counter(sum(E,()))
print(len(P),len(E),'edge end max distance',mx)
print('noncubic',[(i,P[i],C[i])for i in range(len(P))if C[i]!=3])
S=[e for e,s in E.items()if s]
print('dashed',len(S),Counter(sum(S,())).most_common())
json.dump(dict(edges=list(E),S=S,coords=P),open('qstar.json','w'))
