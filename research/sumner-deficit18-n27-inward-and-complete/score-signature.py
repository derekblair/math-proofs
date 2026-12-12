from math import comb
caps={2:2,3:4,4:6,5:8,6:10,7:12,8:14,9:16,10:18,11:21,12:22,13:24,14:26,15:28,16:31,17:41}
from collections import Counter
def parts(rem,small=1):
 if rem==0:
  yield ()
 else:
  for x in range(small,rem+1):
   for p in parts(rem-x,x):
    yield (x,)+p
expected={10:[(11,)],11:[(12,),(2,11)],12:[(13,),(2,12)],13:[(14,),(2,13)],
14:[(15,),(2,14),(3,13),(2,2,13)],15:[(16,),(2,15),(3,14),(2,2,14)],
16:[(17,),(2,16),(3,15),(4,14),(2,2,15),(2,3,14),(2,2,2,14)]}
roster={};total=0
for e in range(1,17):
 for P0 in parts(e):
  if len(P0)>9:continue
  total+=1
  P=tuple(x+1 for x in P0)
  D=9+e
  used=0
  for b in sorted(P,reverse=True):
   if used+caps[b]>D:
    roster.setdefault(e,[]).append(P)
    break
   used+=b
  if e>=10:
   L=P[-1]
   B=list(reversed(P[:-1]))
   used=0;demand=0
   for b in B:
    demand=max(demand,used+caps[b]);used+=b
   assert demand<=6 or P not in expected.get(e,[])
assert {e:set(x) for e,x in roster.items()}=={e:set(x) for e,x in expected.items()}
assert sum(len(x) for x in roster.values())==22

def U(b,l):
 if b==1:return 1
 if l>=b:l=b-1
 c=min(caps[b],3*(b+l)//2-2)
 if b==13 and l<=4:c=min(c,22)
 if b==12 and l<=5:c=min(c,20)
 if b==11 and l<=6:c=min(c,19)
 if l<=3 and b>=5:c=min(c,b+1)
 if l==2:c=min(c,b+(b in (3,5,7)))
 if b==17:c=min(c,max(32,64-2*l))
 return c
M=[(11,10,7,11,38),(11,11,6,9,40),(12,11,6,9,40),(12,12,5,7,42),(13,12,5,7,42),(13,13,4,5,44),(14,13,4,5,44),(13,14,3,3,46),(14,14,3,3,46),(15,14,3,3,46),(14,15,2,2,48),(15,15,2,2,48),(16,15,2,2,48),(14,16,1,1,50),(15,16,1,1,50),(16,16,1,1,50),(17,16,1,1,50)]
def solve(b,e,r,r64,Q,m,k,l):
 D=Q*m-comb(Q,2);a0=9+e
 def F(a):
  if a>=U(b,l):return 100
  return max([max(a-U(b-t,l),2*(a-U(b-t,l)+1-t)) for t in range(1,min(10,l-1,Q-1-m-r64 if e==10 else 10)+1) if a>=U(b-t,l)]+[-1])
 f=[];pops=0
 for K in range(D//(m-k)+1):
  if K<=F(m):continue
  h=Q-K
  Y=[]
  for z in range(m+1):
   a=m-z
   c=K if a<a0 else K-F(a)-1
   if c<0:continue
   while len(Y)>=2 and (Y[-1][1]-Y[-2][1])*(z-Y[-1][0])<=(c-Y[-1][1])*(Y[-1][0]-Y[-2][0]):
    Y.pop()
   Y.append((z,c))
  for R in range(D-(m-k)*K+1):
   arcs=m*K-D+R-comb(K,2)
   if not(0<=arcs<=K*h):continue
   if not h*Y[0][0]<=R<=h*Y[-1][0]:continue
   pops+=1
   if R==h*Y[-1][0]:num=h*Y[-1][1];den=1
   else:
    for (a,u),(c,w) in zip(Y,Y[1:]):
     if h*a<=R<h*c:
      den=c-a;num=h*u*den+(w-u)*(R-h*a)
      break
   if num>=den*arcs:f.append((b,e,Q,m,k,l,K,R))
 return f,pops
F=[];C={}
for b,e,r,r64,q0 in M:
 for Q in range(q0,52):
  k=b-2 if e==10 or e>=14 else b+r-2
  assert e<14 or b==17 or Q-1-(caps[b]-1)>=b-2+r64
  for l in range(2,b):
   for m in range(max(9+e,Q//2),min(U(b,l),34) if b==17 else U(b,l)):
    f,p=solve(b,e,r,r64,Q,m,k,l)
    F+=f;C[b,e]=C.get((b,e),0)+p


assert len(F)==20258 and not any(e==10 for b,e,Q,m,k,l,K,R in F)
assert all(l<b-1 for b,e,Q,m,k,l,K,R in F)
from functools import cache
from itertools import product
from collections import Counter
def piles(s,x=1):
 if not s:
  yield ()
 else:
  for i in range(x,s+1):
   for z in piles(s-i,i):yield (i,)+z
@cache
def sigs(b,l):
 I=b-l
 R=set()
 for g in piles(l):
  h=len(g)
  if h>I or h<2:continue
  def assign(i,rem,P):
   if i==h:
    for r in range(-1,h):R.add(tuple(sorted((g[j],P[j],j==r) for j in range(h))))
    return
   a=P[-1] if i and g[i]==g[i-1] else 1
   for k in range(a,rem-(h-i-1)+1):
    assign(i+1,rem-k,P+(k,))
  assign(0,2*h-2,())
 return sorted(R)
@cache
def trims(b,l,P):
 ret=[]
 for selected in product(*(range(g-int(root)+1) for g,c,root in P)):
  t=sum(selected)
  if not t:continue
  x=l-t+sum(a==g+c-1 for a,(g,c,root) in zip(selected,P))
  # Cap safe even after additional reductions and with demand on arbitrary directions.
  need=tuple(sorted((a for a in selected if a),reverse=True))
  c=U(b-t,x)
  pn=sum(a==1 and g==1 and d==1 for a,(g,d,root) in zip(selected,P))
  possible=[g for a,(g,d,root) in zip(selected,P) if a==g and not root and d==1]
  ret.append((c,need,t,tuple(sorted(possible,reverse=True)),x))
 return ret
@cache
def schedule(b,l,P):
 pool={}
 for c,demand,t,star,x in trims(b,l,P):
  for counts in range(len(star)+1):
   if b-t-counts<2:continue
   for choice in __import__('itertools').combinations(star,counts):
    jobs=sorted([(g+1,g-1) for g in choice]+[(1,0)]*(t-sum(choice)),key=lambda j:-j[1])
    D=sum(b for b,s in jobs);used=0;extra=0
    for w,s in jobs:
     used+=w;extra=max(extra,used+s-D)
    if extra not in pool:pool[extra]=10**6
    pool[extra]=min(pool[extra],U(b-t-counts,min(x,b-t-counts-1)))
 return pool
@cache
def plain(b,l,m,K,P):
 for c,demand,t,star,x in trims(b,l,P):
  E=m-c
  if E<0:continue
  if K<=E:return True
  guards=[E-j//2 for j in range(K-1,E-1,-1)]
  used=0
  for a,v in zip(demand,guards):
   used+=a
   if used>v:break
  else:return True
 return False
@cache
def check(b,l,m,k,K,R,out,P):
 if out>=0 and plain(b,l,m,K,P):return True
 for extra,c in schedule(b,l,P).items():
  if k+extra>=m or extra>out:continue
  if m-c>=K+R//(m-k-extra):return True
 return False
mode=Counter()
seen={}
for b,e,Q,m,k,l,K,R in F:
 out=(33-m) if b==17 else Q-1-m-b-(0 if e==10 or e>=14 else 17-e)
 key=(b,l,m,k,K,R,out)
 if key not in seen:
  seen[key]=[P for P in sigs(b,l) if not check(b,l,m,k,K,R,out,P)]
 if seen[key]:mode[b,e,Q,m,k,l,K]+=1


from collections import defaultdict
@cache
def maps(b,l,P):
 I=b-l;h=len(P)
 arm=[i for i,(g,c,r) in enumerate(P) if c==1 and not r]
 named={i:c for i,(g,c,r) in enumerate(P) if c>=2}
 blank=I-h
 A=[]
 def rec(i,used,anon):
  if i==len(arm):
   yield tuple(zip(arm,A));return
  for j,c in tuple(used.items()):
   if c:
    used[j]-=1;A.append(j)
    yield from rec(i+1,used,anon)
    A.pop();used[j]+=1
  for j in range(anon):
   A.append(-1-j);yield from rec(i+1,used,anon);A.pop()
  if anon<blank:
   A.append(-1-anon);yield from rec(i+1,used,anon+1);A.pop()
 return tuple(rec(0,named,0))
@cache
def newTrims(b,l,P,mp):
 h=len(P);lookup=dict(mp)
 opt=[]
 for j,(g,c,r) in enumerate(P):
  opt.append(tuple((d,0) for d in range(g-int(r)+1))+(((g,1),) if j in lookup else ()))
 Z=set()
 for chosen in product(*opt):
  t=sum(d+a for d,a in chosen)
  n=b-t
  if not (2<=n<b):continue
  inc=Counter(lookup[j] for j,(d,a) in enumerate(chosen) if a)
  L=l-sum(d for d,a in chosen)+sum(j<0 for j in inc)
  jobs=defaultdict(list)
  bad=False
  for j,((g,c,r),(d,a)) in enumerate(zip(P,chosen)):
   if a:
    jobs[lookup[j]].append((g+1,g-1))
   else:
    nd=g+c-d-inc[j]
    if nd<1:bad=True;break
    L+=nd==1
    jobs[j].extend([(1,0)]*d)
  if bad:continue # impossible trim and map, never a real input
  U0=U(n,min(L,n-1))
  shaped=[]
  s0=0
  for J in jobs.values():
   done=need=0
   for z,s in sorted(J,key=lambda p:-p[1]):
    done+=z;need=max(need,done+s);s0=max(s0,s)
   if need:shaped.append(need)
  Z.add((U0,s0,tuple(sorted(shaped,reverse=True))))
 return tuple(Z)
@cache
def mapok(b,l,m,k,K,R,out,P):
 for mp in maps(b,l,P):
  for U0,s0,loads in newTrims(b,l,P,mp):
   E=m-U0
   if E<0 or out<s0 or k+s0>=m:continue
   X=K+(R//(m-k-s0) if s0 else 0)
   if E>=X:break
   used=0
   for c,j in zip(loads,range(X-1,E-1,-1)):
    used+=c
    if used>E-j//2:break
   else:break
  else:return False
 return True
left=Counter()
for b,e,Q,m,k,l,K,R in F:
 out=(33-m) if b==17 else Q-1-m-b-(0 if e==10 or e>=14 else 17-e)
 if any(not mapok(b,l,m,k,K,R,out,P) for P in seen[b,l,m,k,K,R,out]):
  left[b,e,Q,m,k,l,K]+=1


assert sum(left.values())==1634
import sys
print('partitions',total,'queue exceptions',sum(len(x) for x in roster.values()),'candidates',len(F),'anchor residual',sum(left.values()),'modes',sorted(set(k[:2] for k in left)),file=sys.stderr)
for b,e,Q,m,k,l,K,R in F:
 out=(33-m) if b==17 else Q-1-m-b-(0 if e==10 or e>=14 else 17-e)
 for P in seen[b,l,m,k,K,R,out]:
  if not mapok(b,l,m,k,K,R,out,P):
   print(b,e,Q,m,k,l,K,R,out,*[str(g)+str(c)+str(int(r)) for g,c,r in P])
