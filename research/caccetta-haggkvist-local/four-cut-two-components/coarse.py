from exact3 import *
from itertools import permutations
from fractions import Fraction as F
def separator_forms():
 E=list(combinations(range(4),2))
 def perm_sign(S,p):return tuple(S[p[i]][p[j]]-S[p[j]][p[i]]for i,j in E)
 for s in product((-1,0,1),repeat=len(E)):
  S=[[0]*4 for i in range(4)]
  for (i,j),v in zip(E,s):
   if v==1:S[i][j]=1
   if v==-1:S[j][i]=1
  if not any(S[i][j] and S[j][k] and S[k][i]for i,j,k in product(range(4),repeat=3)) and s==min(perm_sign(S,p)for p in permutations(range(4))):
   yield s,S
def maxsupports(S):
 U=sum(1<<i for i,t in enumerate(T)if not any(S[i][j] and t[j]==-1 and t[i]==1 for i,j in product(range(4),repeat=2)))
 C={U}
 for i,n in enumerate(N):
  if U>>i&1:C|={c&n for c in C}
 for a in C:
  b=U&common(a)
  if a and b and a<b and coverage(a)==15 and coverage(b)==15:
   yield actual(a),actual(b)
def macro_clauses(bl,B):
 n=len(B)
 b1=tuple(range(4,4+len(bl[0])));b2=tuple(range(4+len(bl[0]),n))
 group=[(i,)for i in range(4)]+[b1,b2]
 for k in range(1,len(group)):
  for U in combinations(group,k):
   if k==1 and len(U[0])==1 and U[0][0]<4:continue
   ids=sum(U,());pool=set(ids)
   yield tuple(sorted({tuple(1 if j in pool else z for j,z in enumerate(B[i]))for i in ids}))
def partial(B,bl):
 n=len(B); clauses=list(macro_clauses(bl,B))
 base=B[:4]
 q1=(1,)*n
 # w(S) >(2-W)/5 with W<1, and smaller proper sets require selected witnesses.
 # Only universally valid lower mass of separator is encoded; optional class rows are guarded.
 base=base+[(5 if j<4 else 0)+1 for j in range(n)] if False else base
 def rec(rows):
  good,w=full(rows,n)
  if good:return ('dual',w)
  active=[i for i in range(4,n)if w[i]>0]
  # Every actual nonempty class row must hold. Branch on absent class or score.
  # Omitting the guarded row overall is a safe weaker relaxation here.
  miss=[]
  for i,c in enumerate(clauses):
   if all(sum(v*z for v,z in zip(row,w))<1 for row in c):miss.append((len(c),i,c))
  if not miss:return ('primal',w)
  _,i,clause=min(miss)
  branches=[]
  for row in clause:
   sub=rec(rows+[row])
   if sub[0]=='primal':return sub
   branches.append(sub)
  return ('branch',i,branches)
 return rec(base)
if __name__=='__main__':
 c=Counter()
 for s,S in separator_forms():
  for b in maxsupports(S):
   B=matrix(b,S)
   if B is None:continue
   ans=partial(B,b)
   c[ans[0]]+=1
   if ans[0]=='primal':
    print('coarse survivor',s,b,ans[1],c,flush=True);raise SystemExit
 print(c)
