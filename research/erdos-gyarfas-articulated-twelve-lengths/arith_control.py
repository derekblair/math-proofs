from itertools import product
from verify import domain
Powers=tuple(1<<k for k in range(2,25))
special=set()
cases=0
for P,Q,R,even,odd in product(Powers,Powers,Powers,(2,6),(-3,-1,1,3,5)):
 if max(0,even,odd)-min(0,even,odd)>6:continue
 v=R-2-P
 if v%even:continue
 g=v//even
 if abs(g)%2!=1 or Q-1-P!=odd*g:continue
 if abs(g)!=1:
  special.add((P,Q,R,even,odd,g))
 cases+=1
assert special=={(16,32,8,2,-3,-5),(8,64,32,2,5,11),(32,8,4,6,5,-5)}
D=domain()
assert len(D)==58 and max(max(x) for x in D)<=14
print(cases,'finite congruence checks; 3 exceptional triples', sorted(special))
