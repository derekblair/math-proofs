from math import comb
caps={2:2,3:4,4:6,5:8,6:10,7:15,8:16,9:18,10:19,11:21,12:22,13:24,14:26,15:28,16:31,17:41}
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
M=[(13,12,5,7,46),(14,13,4,5,48),(14,14,3,3,50),(15,14,3,3,50),(15,15,2,2,52),(16,15,2,2,52),(15,16,1,1,54),(16,16,1,1,54),(17,16,1,1,54)]
def solve(b,e,r,r64,Q,m,k,l):
 D=Q*m-comb(Q,2);a0=11+e
 def F(a):
  if a>=U(b,l):return 100
  return max([max(a-U(b-t,l),2*(a-U(b-t,l)+1-t)) for t in range(1,min(10,l-1)+1) if a>=U(b-t,l)]+[-1])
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
 for Q in range(q0,56):
  k=b-2 if Q==56-2*r64 else b+r-2
  for l in range(2,b):
   for m in range(max(11+e,Q//2),U(b,l)):
    f,p=solve(b,e,r,r64,Q,m,k,l)
    if f:
     print(b,e,Q,m,k,l,len(f),[(w[-2],w[-1]) for w in f][:20])
    F+=f;C[b,e]=C.get((b,e),0)+p
assert C=={(13,12):0,(14,13):0,(14,14):0,(15,14):0,(15,15):0,(16,15):249,(15,16):0,(16,16):0,(17,16):4070}
assert len(F)==1480 and all(w[:2]==(17,16) and 4<=w[5]<=7 for w in F)
L4=[w for w in F if w[5]==4]
assert len(L4)==26 and all(w[2:5]==(54,28,15) for w in L4)
assert [3-j//2 for j in (3,4)]==[2,1]
print('tested',C,'survivors',len(F))

from functools import cache
from itertools import product
def piles(s,x=1):
 if not s:
  yield ()
 else:
  for i in range(x,s+1):
   for v in piles(s-i,i):yield (i,)+v
def sigs(l):
 I=17-l
 R=set()
 for g in piles(l):
  for ks in product(range(1,len(g)),repeat=len(g)):
   if sum(ks)>2*len(g)-2:continue
   for r in range(-1,len(g)):
    R.add(tuple(sorted((g[i],ks[i],i==r) for i in range(len(g)))))
 return sorted(R)
@cache
def check(l,m,K,P):
 for selected in product(*(range(g-int(root)+1) for g,c,root in P)):
  t=sum(selected)
  if not t:continue
  x=l-t+sum(a==g+c-1 for a,(g,c,root) in zip(selected,P))
  c=U(17-t,x)
  E=m-c
  if E<0:continue
  if K<=E:return True
  guards=[E-j//2 for j in range(K-1,E-1,-1)]
  demand=sorted((a for a in selected if a),reverse=True)
  used=0
  for a,b in zip(demand,guards):
   used+=a
   if used>b:break
  else:return True
 return False
T=[w for w in F if w[5] in (4,5,6,7)]
SM={}
for b,e,Q,m,k,l,K,R in T:
 keyn=l,m,K
 if keyn in SM:continue
 S=sigs(l)
 U0=[P for P in S if not check(l,m,K,P)]
 SM[keyn]=U0
 print("SHAPES",l,m,K,len(S),len(U0),U0[:2])
print('UNCLOSED NUMERIC',sum(bool(SM[w[5],w[3],w[6]]) for w in T))

from collections import Counter
C=Counter((w[2],w[3],w[5],w[6]) for w in T if SM[w[5],w[3],w[6]])
print('residual counts',sorted(C.items()))
for L in (4,5,6):
 print('signatures',L,sorted({p for (l,m,K),V in SM.items() if l==L for p in V}))


assert len(T)==1480
assert sorted(C.items())==[((54,28,4,6),4),((54,29,5,9),10),((54,30,5,10),40),((54,30,5,11),25),((54,30,5,12),10),((54,31,6,15),4),((55,30,5,10),26),((55,30,5,11),12)]
for (l,m,K),P in SM.items():
 for a in P:
  assert l in (4,5,6) and sum(w[2] for w in a)==1
  assert all(g==1 and (c==1 or r) for g,c,r in a)
  assert m-{4:21,5:18,6:15}[l]>=K
assert sum(C.values())==131
for m in (37,38,39):
 for Q,k in ((54,15),(55,16)):
  assert (Q*m-comb(Q,2))//(m-k)<=2*(m-16+1-9)
  assert (Q-1-m)+(m-36)==(17 if Q==54 else 18)
for m in (38,39):
 for l in (11,12):
  v=16-l+(m-36)
  assert (16+l+2*v-3>m)==(m==39 and l==11)
print('D18-N29-SCORE-SIGNATURE-AND-PAIR-REPAIR-CONTROL-PASS')

def excess(e,a=1):
 if e==0:
  yield ()
 else:
  for i in range(a,e+1):
   for w in excess(e-i,i):yield (i+1,)+w
allq=0;bad=[]
for e in range(1,17):
 for w in excess(e):
  if len(w)>11:continue
  allq+=1;used=0
  for b in w[::-1]:
   c=(31 if b==16 else 41 if b==17 else 2*b-2)
   if used+c>11+e:
    bad.append((e,w));break
   used+=b
assert bad==[(12,(13,)),(13,(14,)),(14,(2,14)),(14,(15,)),(15,(2,15)),(15,(16,)),(16,(2,2,15)),(16,(2,16)),(16,(3,15)),(16,(17,))]
print('queue',allq,bad)
