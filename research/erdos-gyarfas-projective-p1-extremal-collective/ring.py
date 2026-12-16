from itertools import product,combinations
D=set()
def add(a,b):D.add(tuple(sorted((a,b))))
for i in range(9):add(i,(i+1)%9)
for i in range(3):add(9,3*i)
# Slots go around boundary, starting with the length-two seam through y_0=0.
arcs=[(8,1,2),(1,2,1),(2,4,2),(4,5,1),(5,7,2),(7,8,1)]
ends=[a for a,b,h in arcs]
for i,v in enumerate(ends):add(v,10+i)
E={tuple(sorted((10+i,10+(i+1)%6))):i for i in range(6)}
D.update(E)
H={v:set()for v in range(16)}
for a,b in D:H[a].add(b);H[b].add(a)
J=[]
for root in H:
 def go(v,p):
  for w in sorted(H[v]):
   if w==root and len(p)>=3 and p[1]<v:
    outer=set()
    for x,y in zip(p[1:]+(root,),p):
     if (e:=E.get(tuple(sorted((x,y))))) is not None:outer.add(e)
    J.append((len(p)-len(outer),int(9 in p),tuple(x-10 for x in p if x>=10),tuple(sorted(outer))))
   elif w>root and w not in p:go(w,p+(w,))
 go(root,(root,))
BAD=(4,8,16,32,64)
def ok(l,k):return not any(l+k<=b<=l+2*k for b in BAD)
def states(h):
 # given d is a low face; A (4,1), P1(5,1), ordinary 6/7.
 for d,k in [(4,1),(5,1),(6,0),(7,0)]:
  t=d-h-2
  if t<1:continue
  if not k:yield(t,0,0,0,d)
  else:
   yield(t,1,0,0,d);yield(t,0,1,0,d)
   if t>1:yield(t,0,0,1,d)
def scan(missing):
 active=[i for i in range(6) if i not in missing]
 C=[x for x in J if not any(j in missing for j in x[-1])]
 seen=hit=0;sample=None
 for S in product(*(tuple(states(arcs[i][2])) for i in active)):
  M=dict(zip(active,S))
  sh={}
  for i,(l,a,b,k,d) in M.items():
   t=(i+1)%6
   if (i in sh and sh[i]!=a) or (t in sh and sh[t]!=b):break
   sh[i]=a;sh[t]=b
   if d==4 and t in M and M[t][-1]==4:break
  else:
   seen+=1
   if all(ok(l+sum(M[i][0]for i in e),k+sum(sh.get(q,0)for q in v)+sum(M[i][3]for i in e))for l,k,v,e in C):
    hit+=1
    if sample is None:sample=sorted(M.items())
 return seen,hit,sample
if __name__=='__main__':
 print('core ring cycle templates',len(J))
 tally=[]
 for n in range(4):
  Q=[(m,*scan(m)[:2]) for m in combinations(range(6),n)]
  H=[q for q in Q if q[-1]]
  assert (H==[((0,2,4),343,131)]) if n==3 else not H
  print('omitted count',n,'tested',sum(q[1]for q in Q),'nonempty',H)
