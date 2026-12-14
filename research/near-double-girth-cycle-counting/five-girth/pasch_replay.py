"""Finite signed four-star and factor routing controls."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

ports=tuple(combinations(range(4),2))
inc=[tuple(e for e in ports if i in e) for i in range(4)]
def opp(e,i):return e[1] if e[0]==i else e[0]
def tab(i,data):
 D=defaultdict(Q)
 for a,w in data:D[a]+=w
 return {k:v for k,v in D.items() if v}
def pair_rows(i,j,RI,RJ):
 e=min(i,j),max(i,j); L=defaultdict(list)
 for x,v in RJ.items():L[x[inc[j].index(e)]].append((x,v))
 for x,u in RI.items():
  for y,v in L[x[inc[i].index(e)]]:
   env=dict(zip(inc[i],x));env.update(zip(inc[j],y))
   yield env,u*v
def contraction(M):
 # Independent exact baseline via two pairs' four crossing keys.
 T=defaultdict(Q)
 other=(0,2),(0,3),(1,2),(1,3)
 for d,u in pair_rows(0,1,M[0],M[1]):T[tuple(d[e] for e in other)]+=u
 return sum((u*T[tuple(d[e] for e in other)] for d,u in pair_rows(2,3,M[2],M[3])),Q(0))

def light_heavy(V,d,t,s,stats):
 D=[{e:Counter(x[inc[i].index(e)] for x in V[i]) for e in inc[i]} for i in range(4)]
 ans=Q(0)
 for mask in range(64):
  # A bit marks a key heavy at both endpoint incidences in the original bags.
  def keep(i,x):
   return all(bool(mask&(1<<ports.index(e))) == (D[i][e][a]>d and D[opp(e,i)][e][a]>d)
              for e,a in zip(inc[i],x))
  W=[{p:w for p,w in X.items() if keep(i,p)} for i,X in enumerate(V)]
  if any(not X for X in W):continue
  if mask==63:
   stats['heavy-pair']+=1
   ans+=contraction(W);continue
  i,j=next(e for q,e in enumerate(ports) if not(mask&(1<<q)))
  p,q=(z for z in range(4) if z not in (i,j))
  E=min(p,q),max(p,q)
  keyp=tuple(e for e in inc[p] if e!=E);keyq=tuple(e for e in inc[q] if e!=E)
  Qs=defaultdict(Q)
  for e,m in pair_rows(i,j,W[i],W[j]):Qs[tuple(e[k] for k in keyp),tuple(e[k] for k in keyq)]+=m
  X=defaultdict(dict);Y=defaultdict(dict)
  for r,key,L in [(p,keyp,X),(q,keyq,Y)]:
   for x,v in W[r].items():
    env=dict(zip(inc[r],x))
    L[tuple(env[e] for e in key)][env[E]]=v
  rem={}
  for (x,y),a in Qs.items():
   if min(len(X[x]),len(Y[y]))<=t:
    stats['tiny-request']+=1
    X0,Y0=(X[x],Y[y]) if len(X[x])<=len(Y[y]) else (Y[y],X[x])
    ans+=a*sum((b*Y0.get(z,0) for z,b in X0.items()),Q(0))
   else:rem[x,y]=a
  if not rem:continue
  R=defaultdict(list);S=defaultdict(list)
  for x in {a for a,b in rem}:
   for z,v in X[x].items():R[z].append((x,v))
  for y in {b for a,b in rem}:
   for z,v in Y[y].items():S[z].append((y,v))
  heavy=[]
  for z in R.keys()&S.keys():
   if min(len(R[z]),len(S[z]))<=s:
    stats['light-middle']+=1
    for (x,u),(y,v) in product(R[z],S[z]):ans+=u*v*rem.get((x,y),0)
   else:heavy.append(z)
  if heavy:
   stats['dense-middle']+=1
   for (x,y),a in rem.items():ans+=a*sum((X[x].get(z,0)*Y[y].get(z,0) for z in heavy),Q(0))
 return ans

R=Random(4191);stats=Counter()
for it in range(220):
 n=R.randrange(2,5)
 V=[tab(i,[(p,R.choice((-3,-2,1,2))) for p in product(range(n),repeat=3) if R.randrange(5)<3]) for i in range(4)]
 d,t,s=(R.randrange(1,8),R.randrange(1,4),R.randrange(1,6))
 assert light_heavy(V,d,t,s,stats)==contraction(V)
assert all(stats[x] for x in ('heavy-pair','tiny-request','light-middle','dense-middle'))
print('PASS 220 signed elementary four-star controls',dict(sorted(stats.items())))

# Test the expanded fourth-order factor equality on real short path
# subfeatures, with all slots (pair/triple/quadruple), and both empty
# and nonempty intersections. In this experiment paths lie on a line,
# so the intersection formula is exact without a girth assumption.
factors=[S for k in (2,3,4) for S in combinations(range(4),k)]
powers={S:(-1)**len(S)*(len(S)-1) for S in factors}
rows=[ [((0,),2),((1,),-3)], [((0,1),1),((1,),2)], [((0,),3)], [((0,1),-2)] ]
def ft(P):
 return [()]+[P[i:j] for i in range(len(P)) for j in range(i+1,len(P)+1)]
def W(S,z):
 t=len(z)
 if not t:return Q(1)
 def F(e):return Q(0) if e<0 else Q(2)**(powers[S]*e)-1
 return F(t)-2*F(t-1)+F(t-2)
Y=[defaultdict(Q) for _ in range(4)]
for i,R in enumerate(rows):
 S0=[S for S in factors if i in S]
 for P,a in R:
  for opts in product(ft(P),repeat=len(S0)):
   keys={e:[] for e in inc[i]};u=Q(a)
   for S,z in zip(S0,opts):
    if i==S[0]:u*=W(S,z)
    for e in [(S[0],r) for r in S[1:]]:
     if i in e:keys[e].append(z)
   Y[i][tuple(tuple(keys[e]) for e in inc[i])]+=u
ans=Q(0)
for T in product(*rows):
 P,a=zip(*T)
 hist=Counter(x for p in P for x in p)
 e=sum(c>=2 for c in hist.values())
 u=Q(2)**e
 for b in a:u*=b
 ans+=u
assert contraction(Y)==ans
print('PASS literal signed fourth-order feature routing, including empty-key baseline')
