from itertools import product
from collections import Counter
from scout import ends,circuits
S0=((0,1),(2,3)); M1=((0,2),(1,3)); M2=((0,3),(1,2))
def cdc(E,T):
 n=1+max(sum(E,()))
 allcir=sorted(circuits(ends(n,E),n),key=lambda F:(len(F),sorted(F)))
 assert T in allcir
 cap=[2-int(e in T)for e in range(len(E))]
 def rec(R):
  if not any(cap):
   yield tuple(R);return
  i=next(i for i,x in enumerate(cap)if x)
  for j,Q in enumerate(allcir):
   if i not in Q or not all(cap[e]for e in Q):continue
   # Canonical among multiple circuits selected at the same pivot.
   if R and R[-1][0]==i and j<R[-1][1]:continue
   for e in Q:cap[e]-=1
   yield from rec(R+[(i,j,Q)])
   for e in Q:cap[e]+=1
 yield from ((T,)+tuple(x[2]for x in R)for R in rec([]))
def paths(E,Q,at,n):
 # Interior pieces after deleting cap vertices. Recover port IDs via the
 # edges between shore and cap, not via labels of cap-side pairings.
 W={i for i in Q if i<at}; P=sorted(i for i in Q if at<=i<at+4)
 A=ends(n,E[:at]); U=set(P)
 if not U:return None
 out=[]
 while U:
  p=U.pop(); v=E[p][0]; F=[];V={v}
  while (row:=[(u,e)for u,e in A[v]if e in W]):
   u,e=row[0];W.remove(e);F.append(e);v=u;V.add(v)
  q=next(q for q in U if E[q][0]==v);U.remove(q)
  out.append((tuple(sorted((p-at,q-at))),frozenset(F),frozenset(V)))
 assert not W
 return out
def cap(E,term,S,m):
 n=1+max(sum(E,()));at=len(E)
 E+=tuple((v,n+int(i in m[1]))for i,v in enumerate(term))+((n,n+1),)
 T=frozenset(S|{at,at+1}|({at+4}if m!=S0 else set()))
 for cover in cdc(E,T):
  ps=[];Cs=[]
  for h,Q in enumerate(cover):
   if (l:=paths(E,Q,at,n)):ps.extend((h,*p)for p in l)
   else:Cs.append(Q)
  s,= [p for p in ps if not p[0]]
  assert s[1]==(0,1)
  h=next(p for p in ps if p[1]==(2,3));R=list(ps);R.remove(s);R.remove(h)
  assert len(R)==2
  pairing=tuple(sorted(p[1]for p in R))
  if m==S0:assert pairing in (M1,M2)
  if m!=S0 and pairing!=m:assert R[0][0]==R[1][0] and not R[0][3]&R[1][3]
  yield (pairing,not bool(R[0][3]&R[1][3]),s,h,R,Cs)
def glue(A,B,E,at,bt):
 assert A[0]==B[0] or A[1] and B[1]
 L=list(A[5])+[frozenset(at+x for x in F)for F in B[5]]
 def stitch(X,Y):
  return frozenset(e for p in X for e in p[2]) | frozenset(at+e for p in Y for e in p[2]) | frozenset(at+bt+i for p in X for i in p[1])
 L+=[stitch([A[2]],[B[2]]),stitch([A[3]],[B[3]])]
 if A[0]==B[0]:
  L.extend(stitch([x],[y])for x in A[4]for y in B[4]if x[1]==y[1])
 else:L.append(stitch(A[4],B[4]))
 n=1+max(sum(E,()))
 C=set(circuits(ends(n,E),n))
 assert all(Q in C for Q in L)
 assert Counter(e for Q in L for e in Q)=={e:2 for e in range(len(E))}
 return len(L)
if __name__=='__main__':
 E=((0,1),(1,2),(2,3),(0,3));S={0}; bt=at=len(E)
 for perm in ((0,1,2,3),(0,1,3,2)):
  G=E+tuple((u+4,v+4)for u,v in E)+tuple((i,j+4)for i,j in enumerate(perm))
  A={m:list(cap(E,(0,1,2,3),S,m))for m in (S0,M1,M2)}
  B={m:list(cap(E,perm,S,m))for m in (S0,M1,M2)}
  print('ports',perm, 'left profile',[(m,sorted(Counter((q[0],q[1])for q in A[m]).items()))for m in A])
  outcomes=Counter()
  for a,b in product(A[S0],B[S0]):
   if a[0]==b[0]:glue(a,b,G,at,bt);outcomes['grouped match']+=1;continue
   for r,t in product(A[b[0]],B[a[0]]):
    if r[0]==b[0]:glue(r,b,G,at,bt);outcomes['left retry']+=1
    elif t[0]==a[0]:glue(a,t,G,at,bt);outcomes['right retry']+=1
    else:
     glue(r,t,G,at,bt)
     outcomes['disjoint fallback differing' if r[0]!=t[0]else 'disjoint fallback equal']+=1
  print('glue exact:',sorted(outcomes.items()))
