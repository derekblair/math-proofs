from itertools import combinations_with_replacement,product
I=((0,0),(1,2),(2,6),(3,6),(3,14),(5,14))
BAD=(4,8,16,32,64)
def mix(a,b):
 if a==b:
  if a in (0,1):return a
  if a in (2,4):return a+1
 if (min(a,b),max(a,b)) in ((2,3),(4,5)):return min(a,b)
 return None
def init(r):
 n=6+r
 arcs=((7,1,2),(1,2,1),(2,3,1),(3,5,2),(5,6,1),(6,7,1))if r==2 else((8,1,2),(1,2,1),(2,4,2),(4,5,1),(5,7,2),(7,8,1))
 k=n+int(r==3)
 E={tuple(sorted((k+i,k+(i+1)%6))):i for i in range(6)}
 D=set()
 def add(a,b):D.add(tuple(sorted((a,b))))
 for i in range(n):add(i,(i+1)%n)
 if r==2:add(0,4)
 else:
  for i in range(3):add(n,3*i)
 for i,(a,b,h) in enumerate(arcs):add(a,k+i)
 D.update(E)
 G={v:set()for v in range(k+6)}
 for a,b in D:G[a].add(b);G[b].add(a)
 J=[]
 for root in G:
  def go(v,p):
   for w in sorted(G[v]):
    if w==root and len(p)>=3 and p[1]<v:
     outer=[];cs=[]
     for i,q in enumerate(p):
      if (a:=E.get(tuple(sorted((q,p[(i+1)%len(p)]))))) is not None:outer.append(a)
      if q>=k:
       a=E.get(tuple(sorted((q,p[i-1]))))
       b=E.get(tuple(sorted((q,p[(i+1)%len(p)]))))
       cs.append((q-k,a,b))
     J.append((len(p)-len(outer),int((0 if r==2 else n) in p),tuple(outer),tuple(cs)))
    elif w>root and w not in p:go(w,p+(w,))
  go(root,(root,))
 return tuple(x[-1]for x in arcs),J

def raw(h,d,a,b):
 for vs in combinations_with_replacement(range(6),d-h-3):
  yield(d-h-2,a,b,sum(I[v][0]for v in vs),sum(I[v][1]for v in vs))
def cycles_fit(C,M):
 S={}
 for i,Q in M.items():
  j=(i+1)%6
  if j in M:
   if (t:=mix(Q[2],M[j][1])) is None:return False
   S[j]=t
 for l,k,e,cs in C:
  lo=l+k+sum(M[i][0]+M[i][3]for i in e)
  hi=l+2*k+sum(M[i][0]+M[i][4]for i in e)
  for i,a,b in cs:
   if a is None or b is None:
    j=b if a is None else a
    t=M[j][1] if j==i else M[j][2]
   else:t=S[i]
   lo+=I[t][0];hi+=I[t][1]
  if any(lo<=p<=hi for p in BAD):return False
 return True
def filter_cycles(J,active):
 return [x for x in J if all(i in active for i in x[2])]
