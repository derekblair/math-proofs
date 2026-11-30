from itertools import combinations, product, permutations
from functools import cache
from collections import Counter, defaultdict
E=tuple(combinations(range(6),2))[1:]
D=3*(1<<20)
rows=tuple(tuple((0,2,1,3)[w[a]^w[b]] for a,b in E)
           for x in product(range(4),repeat=5) if any(x) for w in [(0,*x)])
rot=tuple(tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E)
          for m in ((0,1),(1,0)) for N in permutations(range(2,6)) for p in [m+N])
def stable(f):
 return tuple(p for p in rot if p[8]==8) if len(f)==1 else tuple(p for p in rot if {p[8],p[13]}=={8,13})
@cache
def wt(z):
 c=len(z);x=0
 for v in z:x^=v
 if c==0:return D
 if c==1:return D//3
 return D//(3<<(c-2+int(bool(x or c>=3 and len(set(z))==1))))
# Model T: uniformly proper sibling tags; L: longer stub first, with
# parent/sibling/uniform chosen at its extra step.
@cache
def Q(kind,u,v,m):
 if not (u or v):return (((),4),)
 R=[]
 for s in (1,2,3):
  n=0
  for x in (1,2,3):
   if x==s:continue
   y=x^s
   opts=[(x,y,2)] if kind==0 else (
     [(s,y,2)] if m==0 else [(y,y,2)] if m==1 else [(s,y,1),(y,y,1)])
   n+=sum(w for i,j,w in opts if (not u or i==u) and (not v or j==v))
  if n:R.append(((s,),n))
 return tuple(R)
def Mi(k):return range(1 if k==0 else 3)
def U(k,m):return k==0 or m==2
def transform(G,p):
 a,b,k=G;i,j=p[a],p[b]
 return (min(i,j),max(i,j),0) if k==0 else (i,j,1)
def is_simple_exclude(r,S,C):
 return any(r[f] and r[f]!=c for f,c in zip(S,C))
def defrag(r,F):
 return tuple(v for i,v in enumerate(r) if v and i not in F)
def nzero(R):
 return tuple(a for a in R if a)

@cache
def p1(S,g):
 a,b,k=g
 Y=set(S)|{a,b};scores=[]
 for fix in [(1,)] if len(S)==1 else [(1,c) for c in (1,2,3)]:
  t=[0]*len(Mi(k))
  for r in rows:
   if is_simple_exclude(r,S,fix):continue
   Z=defrag(r,Y);x,y=r[a],r[b]
   bnd=wt(Z+nzero((x,y)))
   for m in Mi(k):
    p=sum(v*wt(Z+q) for q,v in Q(k,x,y,m))//4
    t[m]+=min(p,bnd) if U(k,m) else p
  scores.append(min(t))
 return min(scores)
@cache
def p2(g,h):
 a,b,k=g;c,d,l=h
 Y={8,a,b,c,d}
 t=defaultdict(int)
 for r in rows:
  if r[8] and r[8]!=1:continue
  Z=defrag(r,Y)
  P=nzero((r[a],r[b]));Q_=nzero((r[c],r[d]))
  for m,n in product(Mi(k),Mi(l)):
   A=Q(k,r[a],r[b],m);B=Q(l,r[c],r[d],n)
   w=sum(u*v*wt(Z+x+y) for x,u in A for y,v in B)//16
   if U(l,n):w=min(w,sum(u*wt(Z+x+Q_) for x,u in A)//4)
   if U(k,m):w=min(w,sum(v*wt(Z+y+P) for y,v in B)//4)
   if U(k,m) and U(l,n):w=min(w,wt(Z+P+Q_))
   t[m,n]+=w
 return min(t.values())
maps=list(product(*[[c for c in (1,2,3) if c!=h] for h in (1,2,3)]))
def ports(F,h):
 return ((),) if not h else tuple((s,) for s,c in enumerate(F,1) if c==h)
@cache
def attached(z,g):
 a,b,k=g
 Y={8,z,a,b};t=defaultdict(int)
 for r in rows:
  if r[8] and r[8]!=1:continue
  R=defrag(r,Y);P=nzero((r[a],r[b]))
  for i,F in enumerate(maps):
   for m in Mi(k):
    B=Q(k,r[a],r[b],m);v=0
    for x in ports(F,r[z]):
     w=sum(p*wt(R+x+y) for y,p in B)//4
     v+=min(w,wt(R+x+P)) if U(k,m) else w
    t[i,m]+=v
 return min(t.values())
def canon_p2(a,b):
 return min(tuple(sorted((transform(a,p),transform(b,p)))) for p in stable((8,)))
def canon_attached(a,b):
 return min((p[a],transform(b,p)) for p in stable((8,)))
def verify_one():
 alt=[i for i in range(14) if i!=0]
 direct=[p1((0,),g) for a,b in combinations(alt,2)
                   for g in ((a,b,0),(a,b,1),(b,a,1))]
 assert len(direct)==234 and max(direct)==3112960<D
 H=[]
 for e in combinations([i for i in range(14) if i!=8],2):
  u,v=e
  for a in ((u,v,0),(u,v,1),(v,u,1)):
   if p1((8,),a)>=D:H.append(a)
 assert len(H)==54
 A=[];B=[]
 for g,h in combinations(H,2):
  if set(g[:2])&set(h[:2]):continue
  A.append(p2(*canon_p2(g,h)))
 for g in H:
  for k in range(14):
   if k not in (*g[:2],8):B.append(attached(*canon_attached(k,g)))
 assert len(A)==1029 and len(B)==594
 assert max(A)==3070464 and max(B)==3139584
 assert max(A+B)<D
 print('independent one flexible hard closures',len(A),len(B),'maxima',max(A),max(B),flush=True)
@cache
def companions(u,v):
 S=(8,13)
 Y={*S,u,v}
 best=D*1024
 for c in (1,2,3):
  agg=Counter()
  for r in rows:
   if is_simple_exclude(r,S,(1,c)):continue
   q=r[u],r[v];Z=defrag(r,Y)
   for i,j in product(range(4),repeat=2):
    agg[q,i,j]+=wt(Z+nzero((i,j)))
  for A,B in product(maps,repeat=2):
   k=0
   for x,y in product(range(4),repeat=2):
    for a,b in product(ports(A,x),ports(B,y)):
     k+=agg[(x,y),a[0] if a else 0,b[0] if b else 0]
   best=min(best,k)
 return best
def verify_two():
 R=[i for i in range(14) if i not in (8,13)]
 A=[];B=[]
 for a,b in permutations(R,2):
  S,g=min((tuple(sorted((p[8],p[13]))),(p[a],p[b],1)) for p in stable((8,13)))
  A.append(p1(S,g))
  # Preserve which companion is attached to the first vs second flexible
  # signature under the label map.
  r,s=min((p[a],p[b]) if p[8]==8 else (p[b],p[a]) for p in stable((8,13)))
  B.append(companions(r,s))
 assert len(A)==len(B)==132 and max(A)==2659328 and max(B)==2464256
 assert max(A+B)<D
 print('independent exceptional two flexible hard closures',len(A),len(B),'maxima',max(A),max(B),flush=True)
if __name__=='__main__':
 verify_two()
 verify_one()

@cache
def fixed_two_with_group(S,g):
 a,b,k=g
 W=set(S)|{a,b}
 t=[0 for _ in Mi(k)]
 for r in rows:
  if is_simple_exclude(r,S,(1,2)):continue
  Z=defrag(r,W);u,v=r[a],r[b];old=wt(Z+nzero((u,v)))
  for m in Mi(k):
   w=sum(i*wt(Z+p) for p,i in Q(k,u,v,m))//4
   t[m]+=min(w,old) if U(k,m) else w
 return min(t)
def verify_double_unary():
 bad=[]
 for a,b in combinations(range(14),2):
  m=sum(wt(defrag(r,{a,b})) for r in rows if not is_simple_exclude(r,(a,b),(1,2)))
  if m>=D:bad.append((a,b))
 assert bad==[(8,13),(9,12),(10,11)]
 vals=[]
 for p in bad:
  for a,b in combinations([q for q in range(14) if q not in p],2):
   for g in ((a,b,0),(a,b,1),(b,a,1)):
    canon=min((tuple(sorted(t[i] for i in p)),transform(g,t)) for t in rot)
    vals.append(fixed_two_with_group(*canon))
 assert len(vals)==594 and max(vals)==2918400<D
 print('independent double-unary sister closure',len(vals), 'maximum',max(vals),flush=True)
if __name__=='__main__':verify_double_unary()
