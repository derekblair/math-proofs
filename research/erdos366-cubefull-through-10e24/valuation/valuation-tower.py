import hashlib,math
from array import array
from collections import defaultdict
P=2000000
F=[3,5,17,257,65537,641,274177,59649589127497217,1238926361552897,2424833,
45592577,319489,114689,2710954639361,116928085873074369829035993834596371340386703423373313,
1214251009,825753601,31065037602817,13631489,70525124609]
C={
18533742247:(6,[(2,1),(3,3),(181,1),(1896229,1)]),
116503103764643:(2,[(2,1),(7,1),(449,1),(18533742247,1)]),
59649589127497217:(3,[(2,9),(116503103764643,1)]),
3853149761:(6,[(2,6),(5,1),(719,1),(16747,1)]),
1238926361552897:(3,[(2,11),(157,1),(3853149761,1)]),
2710954639361:(3,[(2,16),(5,1),(11,1),(752107,1)]),
2937316727:(5,[(2,1),(2833,1),(518411,1)]),
761145015334071629:(2,[(2,2),(13,1),(1439,1),(3463,1),(2937316727,1)]),
643620696810643:(2,[(2,1),(3,2),(127,1),(50153,1),(5613799,1)]),
8717008205877092841673:(10,[(2,3),(3,2),(188107,1),(643620696810643,1)]),
116928085873074369829035993834596371340386703423373313:(5,[(2,16),(3,3),(9959563,1),(761145015334071629,1),(8717008205877092841673,1)]),
1214251009:(7,[(2,21),(3,1),(193,1)]),
825753601:(23,[(2,19),(3,2),(5,2),(7,1)]),
31065037602817:(5,[(2,19),(3,1),(7,1),(2821517,1)]),
77158673929:(11,[(2,3),(3,3),(7,1),(73,1),(699053,1)]),
70525124609:(3,[(2,21),(33629,1)]),
170141183460469231731687303715884105727:(43,[(2,1),(3,3),(7,2),(19,1),(43,1),(73,1),(127,1),(337,1),(5419,1),(92737,1),(649657,1),(77158673929,1)])
}
from functools import cache
@cache
def prime(p):
 if p not in C:
  return p<10**10 and p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
 a,fac=C[p]
 return (math.prod(q**v for q,v in fac)==p-1 and all(prime(q) for q,v in fac)
     and pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,v in fac))
def sieve(P):
 order=array('I',range(P+1))
 for p in range(2,math.isqrt(P)+1):
  if order[p]!=p:continue
  for q in range(p*p,P+1,p):
   if order[q]==q:order[q]=p
 return order
def factor(s,n):
 d={}
 while n>1:
  p=s[n];n//=p;d[p]=d.get(p,0)+1
 return d

def ruleset():
 sp=sieve(P)
 rules=[];rulesP=defaultdict(list)
 for p in range(3,P+1,2):
  if sp[p]!=p:continue
  o=p-1
  for q in factor(sp,o):
   while o%q==0 and pow(2,o//q,p)==1:o//=q
  assert (p-1)%o==0 and pow(2,o,p)==1
  c=pow(2,o,p**3)
  if c==1:continue
  v=2 if c%p**2==1 else 1
  rules.append((p,o,v))
  if o%2==0:
   d=o//2;k=(d&-d).bit_length()-1
   assert pow(2,d,p)==p-1
   rulesP[k].append((p,d,v))
 m=(1<<127)-1
 assert prime(m) and prime(127) and pow(2,127,m*m)==m+1
 rules.append((m,127,1))
 return rules,rulesP

def closed(seed,rules):
 E=seed;trace=[]
 while True:
  added=0
  for p,d,v in rules:
   r=p**(3-v)
   if E%d==0 and E%r:
    # Every active least-order prime is larger than and coprime to d.
    assert math.gcd(p,d)==1
    trace.append((p,d,v));E=math.lcm(E,r);added+=1
  if not added:return E,trace

def summarize(tag,E,tr):
 print(tag,len(str(E)),len(tr),hashlib.sha256(str(E).encode()).hexdigest(),flush=True)
def main():
 r,ps=ruleset()
 assert len(r)==148933
 outs={}
 for tag,seed,rr in [('minus even',2,r),('minus multiple3',3,r)]+[(f'plus v2={k}',2**k,ps[k])for k in range(3)]:
  E,tr=closed(seed,rr)
  outs[tag]=E
  summarize(tag,E,tr)
 assert [len(str(x)) for x in outs.values()]==[3863,262,72,405,47]
 target=1<<20
 bounds=[]
 for k,p in enumerate(F):
  d=1<<k
  assert prime(p) and pow(2,d,p)==p-1 and pow(2,d,p*p)!=p*p-1
  B=d*p*p
  if k<=2:B=math.lcm(B,outs[f'plus v2={k}'])
  if k==3:
   assert B==528392
   for q in (4227137,638297537):
    assert prime(q) and math.gcd(q,B)==1
    assert pow(2,B,q)==q-1 and pow(2,B,q*q)!=q*q-1
   B*=4227137**2*638297537**2
  assert B>=target
  bounds.append(B)
 print('PLUS uniform exponent exclusion',target,'Fermat levels',len(F),'min certified E across known levels',min(bounds))
 print('PLUS v2=3 strengthened E',bounds[3])
if __name__=='__main__':main()
