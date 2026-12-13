from itertools import product
def res(a):return a==1,a==2
def gate(l,r):
 a,b=l;c,d=r;z=not(a or b);w=not(c or d)
 return (a and w) or (z and c) or (b and d),(b and w) or (z and d) or (a and c)
for a,b in product(range(3),repeat=2):
 assert gate(res(a),res(b))==res((a+b)%3)
for t in (0,1,2,3,4):
 possible=[v for v in range(-8,9) if (v-t)%4==0 and (v-t)%3==0]
 assert possible==[t] or t==4 and possible==[-8,4]
 if t==4:assert (-8)**2>t*t
print('modulo-three gate and modulo-twelve residual alternatives verified')
