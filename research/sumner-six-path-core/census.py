from itertools import product
from math import comb
import json,sys
L=15
S=comb(L+11,11)-2*comb(L+9,9)+comb(L+7,7)
F=0 if L%2 else comb(L//2+5,5)-comb(L//2+3,3)
assert 8*S+2*F==42253568
rows=json.load(sys.stdin)
def variants(x):
 b=[(x>>i)&1 for i in range(5)]; r=sum(v<<i for i,v in enumerate(b[::-1]))
 return {x,x^31,r,r^31}
assert all(len(variants(k))==4 for k in (1,3))
assert variants(1).isdisjoint(variants(3))
ct=[]
for block in rows['width7'].values():
 for group in block:
  n=0
  for v in group['remain']:
   b=v.count(3); t=L-sum(v)
   if t>=0: n+=comb(t+b-1,b-1) if b else (t==0)
  ct.append(n)
assert sum(rows['width6'].values())==4486
assert ct==[11,66,11,78,286]
assert sum(ct)==452 and sum(ct[i] for i in (1,2,4))==363
print('order21 six-spine reversal census',8*S+2*F,'caps lifted',ct,'363 open after analytic plain groups')
