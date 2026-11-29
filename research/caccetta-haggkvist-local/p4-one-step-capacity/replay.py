from fractions import Fraction as Q
from itertools import product,combinations
def one(a,b,p,q,E,F):
 return 5*b*b*q+6*b*E+6*(a-2*b)*F-6*(p+q)*b*q
def lower(a,b,p,q):
 E=max(Q(0),(a*p-Q(3,2)*p*p)/3)
 F=max(Q(0),(b*q-Q(3,2)*q*q)/3) if a>=2*b else p*q-E
 assert a<2*b or E+F<=p*q
 assert a>b or a>=2*b
 return one(a,b,p,q,E,F)
def p4(p,q):
 A=81*q-11;B=4-27*p
 r=4-9*p-18*q
 x=(3*q+r/3-Q(1,3),-3*q-2*r/3+Q(2,3),9*q-r-1,4-27*q)
 return A,B,x,r
p,q=Q(97,700),Q(99,700)
a,b,_,_=p4(p,q)
assert lower(a,b,p,q)==Q(205993,343000000)>0
p,q=Q(197,1400),Q(199,1400)
a,b,x,r=p4(p,q);W=sum(x)+r+p+q;d=(1-W)/2
assert x==tuple(Q(v,1400) for v in (212,173,146,227))
assert r==Q(245,1400) and W==Q(1399,1400)
assert (a,b)==(Q(719,1400),Q(281,1400)) and a+b>p+4*q
e,f=Q(3,200),Q(1,10000)
assert 0<e and 0<f and e+f<p*q
assert a*p <= Q(3,2)*p*p-d*p/2+3*e
assert b*q <= Q(3,2)*q*q-d*q/2+3*f
assert one(a,b,p,q,e,f)+(2*b*d-d*d)*q<0
assert one(b,a,q,p,f,e)+(2*a*d-d*d)*p<0
assert lower(a,b,p,q)+(b-d)*q*q+d*b*q==Q(372607,274400000)>0
print('excluded point (97,99)/700; surviving bidirectional relaxed control (197,199)/1400 requires non-singleton low class')
def validate(w,E):
 n=len(w)
 r=[a+3*sum(w[j]for j in range(n)if (i,j)in E)for i,a in enumerate(w)]
 rs=sorted(set(r))
 if len(rs)!=2:return False
 b,a=rs;U={i for i in range(n)if r[i]==b};T=set(range(n))-U
 p=sum(w[i]for i in T);q=sum(w[i]for i in U);P=p+q
 e=sum(w[i]*w[j]for i,j in E if i in T and j in U)
 f=sum(w[i]*w[j]for i,j in E if i in U and j in T)
 for L,R,at,bt,pp,qq,ee,ff in [(T,U,a,b,p,q,e,f),(U,T,b,a,q,p,f,e)]:
  extra=0
  for i in R:
   z=w[i];N={j for j in range(n)if (i,j)in E};bi=sum(w[j]for j in range(n)if (j,i)in E);S=sum(w[j]**2 for j in N)
   extra+=z*z*(6*(P-bi)-5*z)+3*z*S
  assert one(at,bt,pp,qq,ee,ff)+extra<=0
  dm=min(w);assert extra>=(2*bt*dm-dm*dm)*qq>0
 return True
count=0
for n in range(2,6):
 es=list(combinations(range(n),2))
 for v in product(range(3),repeat=len(es)):
  E={(i,j)if b==1 else (j,i)for (i,j),b in zip(es,v)if b}
  if any((b,c)in E and(c,a)in E for a,b in E for c in range(n)):continue
  for w in ([1]*n,[i%2+1 for i in range(n)]):count+=validate(w,E)
print('exhaustive exact two-score applications:',count)
