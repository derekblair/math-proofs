from verify4 import *
def k_forms(nonedge=2):
 es=list(combinations(range(4),2))
 for s in product((-1,0,1),repeat=6):
  if s.count(0)!=nonedge:continue
  E={(a,b)if q==1 else (b,a) for (a,b),q in zip(es,s) if q}
  if any((b,c)in E and(c,a)in E for a,b in E for c in range(4)):continue
  def sig(p):return tuple(int((p[a],p[b])in E)-int((p[b],p[a])in E)for a,b in es)
  if s!=min(sig(p)for p in perms):continue
  keep={i for i,t in enumerate(T)if all(not(t[a]==1 and t[b]==-1)for a,b in E)}
  U=sum(1<<i for i in keep)
  states={U}
  for i in keep:states|={v&N[i]for v in states}
  for a in states:
   b=U&common(a)
   if a>=b or not a:continue
   bl=tuple(tuple(T[i]for i in bits(z))for z in (a,b))
   if not all(all(any(t[i]for t in c) for i in range(4))for c in bl):continue
   if upper(bl,s)is not None:yield s,bl
def replay(s,bl,tree):
 B=upper(bl,s);C=upper(tuple(tuple(tuple(-x for x in t)for t in b)for b in bl),tuple(-a for a in s))
 assert B is not None and C is not None
 n=len(B);allm=(1<<n)-1; mats=[B,C]
 rows0=[tuple(1+2*(a==b)for b in range(n))for a in range(n)]
 starts=(4,4+len(bl[0]),n)
 extra=rows0[:4]
 for j,c in enumerate(bl):
  for t in range(4):
   extra.append(tuple(1+2*(starts[j]<=i<starts[j+1] and bool(c[i-starts[j]][t]))for i in range(n)))
 labels=[(i,)for i in range(4)]+[tuple(range(starts[j],starts[j+1]))for j in (0,1)]
 def opts(M,U):
  return sorted({tuple(1 if j in U else v for j,v in enumerate(M[i]))for i in U})
 macros=[]
 for M in mats:
  macros.append([opts(M,sum(U,()))for k in range(1,6)for U in combinations(labels,k)
   if not (k==1 and len(U[0])==1 and U[0][0]<4)])
 def rec(st,z,live,t):
  kind,*r=t; count[kind]+=1
  def choose(j):
   assert j>=4 and not(live>>j&1)and not(z>>j&1)
   return ([st[i]+[mats[i][j],rows0[j]]for i in (0,1)],z,live|(1<<j))
  def omit(z2):
   assert not z2&live
   return (st,z|z2,live)
  def add(q,row):
   new=st.copy();new[q]=new[q]+[row]
   return (new,z,live)
  if kind=='dual':
   q,y=r; assert q in (0,1)
   y=list(map(Q,y));Rs=st[q]+[tuple(-a for a in row)for row in mats[q][:4]]
   assert len(y)==len(Rs) and min(y)>=0 and sum(y[:-4])-sum(y[-4:])>=1
   assert all(sum(t*row[j]for t,row in zip(y,Rs))<=1 for j in range(n)if not z>>j&1)
   return
  sig,children=r
  if kind=='guard':
   j=sig; assert j>=4 and not (z>>j&1) and not(live>>j&1)
   branches=[omit(1<<j),choose(j)]
  elif kind=='path':
   u,v=sig
   assert 0<=u<n and 0<=v<n and u!=v and min(u,v)<4
   assert not(z>>u&1 or z>>v&1) and B[u][v]==B[v][u]==0
   wit=[j for j in range(n)if B[u][j]==B[j][v]==3]
   assert all(j>=4 and not(live>>j&1)for j in wit if not(z>>j&1))
   branches=[omit(1<<j) for j in (u,v) if not(live>>j&1)]
   branches += [choose(j)for j in wit if not(z>>j&1)]
  elif kind=='macro':
   q,k=sig; branches=[add(q,row)for row in macros[q][k]]
  else:
   assert kind=='union'
   q,U=sig;assert 2<=len(U)<n and U==sorted(set(U)) and min(U)>=0 and max(U)<n
   um=sum(1<<j for j in U)
   branches=[]
   if not(um&live):branches.append(omit(um))
   if not((allm^um)&live):branches.append(omit(allm^um))
   branches.extend(add(q,row)for row in opts(mats[q],U))
  assert len(branches)==len(children)
  for (S,Z,L),t2 in zip(branches,children):rec(S,Z,L,t2)
 count=Counter()
 rec([M[:4]+extra for M in mats],0,15,tree)
 return count
if __name__=='__main__':
 want=set(k_forms());assert len(want)==15;seen=set();ct=Counter()
 for l in Path('dense.jsonl').read_text().splitlines():
  s,b,t=json.loads(l);s=tuple(s);b=tuple(tuple(tuple(a)for a in c)for c in b)
  assert (s,b)in want-seen;seen.add((s,b))
  ct.update(replay(s,b,t))
 assert seen==want
 print('verified all 15 maximal dense separator cases:',dict(ct))
