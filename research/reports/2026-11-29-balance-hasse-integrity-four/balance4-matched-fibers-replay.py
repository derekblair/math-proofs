from functools import cache
from itertools import combinations,permutations
from collections import Counter

T=tuple((1,a,b) for a in range(3) for b in range(3))+tuple((2,a,b) for a in range(5) for b in range(5))

def build(C):
 E=[];n=2
 for t in C:
  m,a,b=T[t]
  if m==2:E.append((n,n+1))
  for i,f in enumerate((a,b)):
   if not f:continue
   j=n+(f-1)//2
   E.append((i,j) if f%2 else (j,i))
  n+=m
 return n,E

def sig(t,O):
 m,f,g=T[t];lo=[0]*m;hi=[3]*m
 for i,d in enumerate((f,g)):
  if not d:continue
  j=(d-1)//2;r=O.index(i)+1
  if d%2:lo[j]=max(lo[j],r)
  else:hi[j]=min(hi[j],r)
 if m==2:hi[0]=min(hi);lo[1]=max(lo)
 if any(x>=y for x,y in zip(lo,hi)):return None
 return tuple(zip(lo,hi,(-1,1) if m==2 else (0,)))

def test():
 bad=[];good=0;compared=0
 for o in ((0,1),(1,0)):
  for x,y in combinations(range(34),2):
   a,b=sig(x,o),sig(y,o)
   if a is None or b is None:continue
   wx,wy=T[x][0],T[y][0]
   n,E=build([x,y]);E.append(o)
   tested=[(i+2,j+2+wx) for i,c in enumerate(a) for j,d in enumerate(b)
           if c[:2]==d[:2] and c[2]*d[2]>=0]
   if not tested:continue
   rec={}
   for P in permutations(range(n)):
    pos=[0]*n
    for i,u in enumerate(P):pos[u]=i
    if any(pos[i]>pos[j] for i,j in E):continue
    A,B=pos[o[0]],pos[o[1]]
    k=(A,B-A-1,n-B-1)
    row=rec.setdefault(k,[0]*(1+len(tested)));row[0]+=1
    for z,(i,j) in enumerate(tested,1):row[z]+=pos[i]<pos[j]
   for z,pair in enumerate(tested,1):
    compared+=1
    if all(r[0]<=3*r[z]<=2*r[0] for r in rec.values()):good+=1
    else:bad.append((o,x,y,pair,[r for r in rec.values() if not r[0]<=3*r[z]<=2*r[0]][:1]))
 print('checked matched witness pairs',compared,'fibers always balanced',good,'bad',len(bad),bad[:10])
if __name__=='__main__':test()
