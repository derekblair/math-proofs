from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from functools import lru_cache
a=ArgumentParser()
a.add_argument('support',type=lambda x:int(x,16))
a.add_argument('negative',type=lambda x:int(x,16))
a.add_argument('out')
a.add_argument('--budget',type=int,default=12)
a.add_argument('--skip-unsigned',action='store_true')
a.add_argument('--sign-count',action='store_true')
a.add_argument('--xor-normal',action='store_true')
a.add_argument('--fix-sites',type=Path)
args=a.parse_args()
n=1
clauses=[(1,)]
T=1;F=-1
def new():
 global n
 n+=1;return n
def clause(*xs):
 if T in xs:return
 s=set(xs)-{F}
 if any(-x in s for x in s):return
 clauses.append(tuple(sorted(s,key=lambda v:(abs(v),v))))
def conj(a,b):
 if a==b or b==T:return a
 if a==T:return b
 if a==F or b==F or a==-b:return F
 return and_sorted(*sorted((a,b)))
@lru_cache(None)
def and_sorted(a,b):
 o=new();clause(-o,a);clause(-o,b);clause(o,-a,-b);return o
def either(a,b):return -conj(-a,-b)
def xor(a,b):
 if a==F:return b
 if b==F:return a
 if a==T:return -b
 if b==T:return -a
 if a==b:return F
 if a==-b:return T
 if a<0:return -xor(-a,b)
 if b<0:return -xor(a,-b)
 return xor_sorted(*sorted((a,b)))
@lru_cache(None)
def xor_sorted(a,b):
 o=new()
 for p,q in product((0,1),repeat=2):
  clause((-a if p else a),(-b if q else b),o if p^q else -o)
 return o
def disj(xs):
 o=F
 for x in xs:o=either(o,x)
 return o
def shape(A,B,subtract=False):
 carry=T if subtract else F;O=[]
 for a,b in zip(A,B):
  if subtract:b=-b
  ab=xor(a,b);O.append(xor(ab,carry))
  carry=either(conj(a,b),conj(ab,carry))
 return tuple(O)
def addtree(xs,w):
 if not xs:return (F,)*w
 if len(xs)==1:return (xs[0],)+(F,)*(w-1)
 mid=len(xs)//2
 return shape(addtree(xs[:mid],w),addtree(xs[mid:],w))
def upper(A,k):
 if k<0:return F
 if k>=2**len(A)-1:return T
 o=T
 for i,x in enumerate(A):
  o=either(-x,o) if k>>i&1 else conj(-x,o)
 return o
def fixed(A,k):
 for i,x in enumerate(A):clause(x if k>>i&1 else -x)
# Field element (+ indicator, - indicator) with (0,0) for zero.
def plus3(A,B):
 a,b=A;c,d=B
 zA=-either(a,b);zB=-either(c,d)
 return disj((conj(a,zB),conj(c,zA),conj(b,d))),disj((conj(b,zB),conj(d,zA),conj(a,c)))
def neg3(x):return x[::-1]
def wh(v,add,sub):
 v=list(v);stride=1
 while stride<len(v):
  for i in range(len(v)):
   if i&stride:continue
   j=i|stride;a,b=v[i],v[j];v[i],v[j]=add(a,b),sub(a,b)
  stride*=2
 return v
def atmost(xs,k):
 if k>=len(xs):return
 if k<0:clause();return
 levels=[F]*(k+1)
 for x in xs:
  levels=[either(old,conj(x,T if i==0 else levels[i-1])) for i,old in enumerate(levels)]
  clause(-levels[-1])
S=args.support;N=args.negative
assert S.bit_count()==10 and not (N&~S)
c=lambda x,y:1-2*((x&y).bit_count()%2)
P=[[new() for x in range(32)] for i in range(4)]
M=[[new() for x in range(32)] for i in range(4)]
if args.fix_sites:
 import ast
 Z=ast.literal_eval(args.fix_sites.read_text())
 assert len(Z)==4 and all(len(z)==32 for z in Z)
 for i,z in enumerate(Z):
  for x,v in enumerate(z):
   assert v in (-1,0,1)
   clause(P[i][x] if v==1 else -P[i][x]);clause(M[i][x] if v==-1 else -M[i][x])
def match(bits,k):
 o=T
 for i,lit in enumerate(bits):o=conj(o,lit if k>>i&1 else -lit)
 return o
O=[]
negcounts=[]
for i in range(4):
 for p,m in zip(P[i],M[i]):clause(-p,-m)
 O.append([either(p,m) for p,m in zip(P[i],M[i])])
 fixed(addtree(O[i],6),5+(i==3))
 if args.sign_count:
  lim=6 if i==3 else 2
  kbits=addtree(M[i],6)
  clause(upper(kbits,lim))
  negcounts.append([match(kbits,k) for k in range(lim+1)])
 if i<3:
  if args.xor_normal:
   from functools import reduce
   for j in range(5):
    clause(-reduce(xor,(O[i][x] for x in range(32) if x>>j&1),F))
  else:clause(O[i][0])
def vec(o):return (o,F,F,F,F,F)
UW=[wh([vec(o) for o in oo],shape,lambda a,b:shape(a,b,True)) for oo in O] if not args.skip_unsigned else None
SW=[wh(list(zip(p,m)),plus3,lambda a,b:plus3(a,neg3(b))) for p,m in zip(P,M)]
zeros=[]
for y in range(32):
 U=sum(c(x,y)*(1-2*(N>>x&1)) for x in range(32) if S>>x&1)%3
 A=sum(c(x,y) for x in range(32) if S>>x&1)
 if y and UW is not None:
  L=11-abs(A)
  if args.xor_normal:
   D=[[-3,1,5]]*3+[list(range(-6,7,2))]
   labels=[{k:match(UW[i][y],k) for k in d} for i,d in enumerate(D)]
   for label in labels:clause(*label.values())
   if args.sign_count:
    for i,(label,Sv) in enumerate(zip(labels,(w[y] for w in SW))):
     m=5+(i==3)
     vpos,vneg=Sv
     valueLits=[(-vpos,-vneg),(vpos,-vneg),(-vpos,vneg)]
     for u,ut in label.items():
      h=(m-u)//2
      for k,kt in enumerate(negcounts[i]):
       allowed={(u-2*k+4*r)%3 for r in range(max(0,k-(m-h)),min(k,h)+1)}
       for j in set(range(3))-allowed:
        clause(-ut,-kt,*(-v for v in valueLits[j]))
   for t in product(*D):
    if any(abs(sum(c(i,q)*t[i] for i in range(4)))>L for q in range(4)):
     clause(*(-labels[i][k] for i,k in enumerate(t)))
  else:
   for b in wh([UW[i][y] for i in range(4)],shape,lambda a,b:shape(a,b,True)):
    # Recode signed to unsigned by shifting by 32.
    d=b[:-1]+(-b[-1],)
    clause(upper(d,32+L));clause(-upper(d,31-L))
 for plus,minus in wh([SW[i][y] for i in range(4)],plus3,lambda a,b:plus3(a,neg3(b))):
  if U==0:
   z=-either(plus,minus);zeros.extend((z,z))
  else:
   zeros.extend((plus,minus))
atmost(zeros,args.budget)
p=Path(args.out)
p.write_text(f'p cnf {n} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
print(n,len(clauses),flush=True)
