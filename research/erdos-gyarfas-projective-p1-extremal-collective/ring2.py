from itertools import product,combinations,permutations
from local import *
I=((0,0),(1,2),(2,6),(3,6),(3,14),(5,14))
D=set()
def add(a,b):D.add(tuple(sorted((a,b))))
for i in range(8):add(i,(i+1)%8)
add(0,4)
arcs=((7,1,2),(1,2,1),(2,3,1),(3,5,2),(5,6,1),(6,7,1))
for i,(a,b,h) in enumerate(arcs):add(a,8+i)
E={tuple(sorted((8+i,8+(i+1)%6))):i for i in range(6)}
D.update(E)
G={x:set()for x in range(14)}
for a,b in D:G[a].add(b);G[b].add(a)
J=[]
for root in G:
 def go(v,p):
  for w in sorted(G[v]):
   if w==root and len(p)>=3 and p[1]<v:
    outer=[];corner=[]
    for i,q in enumerate(p):
     if (t:=E.get(tuple(sorted((q,p[(i+1)%len(p)]))))) is not None:outer.append(t)
     if q>=8:corner.append((q-8,E.get(tuple(sorted((q,p[i-1])))),E.get(tuple(sorted((q,p[(i+1)%len(p)])))) ))
    J.append((len(p)-len(outer),int(0 in p),tuple(outer),tuple(corner)))
   elif w>root and w not in p:go(w,p+(w,))
 go(root,(root,))
a0=(0,0,0,1);p1=(0,0,0,0,1)
ordinary=(a0,p1,(0,)*6,(0,)*7)
center=((0,0,0,1,1,1),(0,0,0,0,0,1,1),(0,0,0,1,3,3,3))
def options(i):
 h=arcs[i][2]
 for F in (center if i==0 else ordinary):
  p=diff(F,(0,1,0) if i==0 else (0,)*(h+1))
  if len(p)<2:continue
  for a,b in product(sorted(set(p)),repeat=2):
   if (z:=diff(p,(a,b))) is not None:
    yield (len(F)-2-h,a,b,sum(I[w][0]for w in z),sum(I[w][1]for w in z),len(F))
def run(missing):
 active=[i for i in range(6) if i not in missing]
 C=[j for j in J if not any(e in missing for e in j[2])]
 nn=hh=0;fst=None
 for T in product(*(tuple(options(i))for i in active)):
  M=dict(zip(active,T));sh={}
  for i,q in M.items():
   j=(i+1)%6
   if j in M:
    if (t:=third(q[2],M[j][1])) is None:break
    if q[-1]==M[j][-1]==4:break
    sh[j]=t
  else:
   nn+=1
   def bad(C):
    l,k,edges,cs=C
    low=l+k+sum(M[e][0]+M[e][3]for e in edges)
    high=l+2*k+sum(M[e][0]+M[e][4]for e in edges)
    for i,a,b in cs:
     if a is None or b is None:
      e=b if a is None else a
      t=M[e][1] if e==i else M[e][2]
     else:t=sh[i]
     low+=I[t][0];high+=I[t][1]
    return any(low<=p<=high for p in (4,8,16,32,64))
   if not any(bad(X)for X in C):
    hh+=1;fst=fst or sorted(M.items())
 return nn,hh,fst
if __name__=='__main__':
 print('ring2 templates',len(J))
 for k in range(3):
  Q=[(m,*run(m)) for m in combinations(range(6),k)]
  H=[q for q in Q if q[2]]
  if k<2:assert not H
  else:
   assert len(H)==1 and H[0][:3]==((0,3),729,1)
   assert all(r[-1]==7 and r[1:5]==(0,0,0,0) for i,r in H[0][3])
  print('omitted count',k,'tested',sum(q[1]for q in Q),'nonempty',H)
