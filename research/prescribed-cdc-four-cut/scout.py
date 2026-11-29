from itertools import product
def ends(n,E):
 A=[[]for _ in range(n)]
 for i,(u,v)in enumerate(E):A[u].append((v,i));A[v].append((u,i))
 return A
def circuits(A,bound):
 for v in range(len(A)):
  def rec(P,F):
   for u,e in A[P[-1]]:
    if len(P)>=3 and u==v and P[1]<P[-1]:yield frozenset(F+[e])
    if len(P)<bound and u>v and u not in P:yield from rec(P+[u],F+[e])
  yield from rec([v],[])
def reaches(A,s,T,t=None):
 V={s};P=[s]
 for u in P:
  for v,e in A[u]:
   if e not in T and v not in V:V.add(v);P.append(v)
 return len(V)==len(A) if t is None else t in V
def theta(A,u,v,T,zero):
 def rec(P,F):
  for w,e in A[P[-1]]:
   if w in P or e in T or e==zero:continue
   if w==v:
    if reaches(A,u,T|set(F)|{e,zero},v):return F+[e,zero]
   else:
    R=rec(P+[w],F+[e])
    if R:return R
 return rec([u],[])
def col(E,A,S,zero=None):
 # At contracted prescribed cycle each boundary edge value xors to zero; with one
 # prescribed cycle this condition follows by summing the unchanged vertex equations.
 H=set(range(len(E)))-S
 rows=[[e for _,e in row if e in H and e!=zero]for row in A if all(e not in S for _,e in row)]
 ed=[[]for _ in E]
 for j,R in enumerate(rows):
  for e in R:ed[e].append(j)
 v={e:0 for e in H if e==zero}
 def rec():
  forced=[];slots=[]
  for R in rows:
   s=0;und=[]
   for e in R:
    if e in v:s^=v[e]
    else:und.append(e)
   if len(und)==0 and s:return None
   if len(und)==1:
    if not s:return None
    forced.append((und[0],s))
  if forced:
   e,s=forced[0];v[e]=s;p=rec();del v[e];return p
  U=H-v.keys()
  if not U:return dict(v)
  e=max(sorted(U),key=lambda e:sum(sum(f in v for f in rows[j]) for j in ed[e])+len(ed[e]))
  # Fix symmetry on first used nonzero color.
  for s in (range(1,4)if any(v.values())else[1]):
   v[e]=s;p=rec();del v[e]
   if p:return p
  return None
 return rec()
def probe(E,size):
 A=ends(1+max(sum(E,())),E); rejected=0
 for S in circuits(A,size):
  if not reaches(A,0,S) or col(E,A,S):continue
  rejected+=1
  for e,(u,v) in enumerate(E):
   if e in S:continue
   Q=theta(A,u,v,S,e)
   if Q is not None and (p:=col(E,A,S,e)):
    print('WITNESS',E,sorted(S),e,sorted(Q),sorted(p.items()),'rejected supports before witness',rejected,flush=True);return
 print('no witness', 'non4flow quotients',rejected,flush=True)
def flower(n):
 E=[]
 for i in range(n):
  E.extend((4*i,4*i+j)for j in range(1,4))
  E.extend((4*i+j,4*(i+1)+j)for j in range(1,4)if i<n-1)
 E.extend([(4*(n-1)+1,1),(4*(n-1)+2,3),(4*(n-1)+3,2)])
 return sorted(tuple(sorted(e)) for e in E)
if __name__=='__main__':
 E=sorted((tuple(sorted(e)) for i in range(5)for e in [(i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5)]))
 probe(E,7)
 probe(flower(5),8)
