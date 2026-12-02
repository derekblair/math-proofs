from collections import Counter
from pathlib import Path
def parse(p):
 return [tuple(map(int,x.split()[1:])) for x in Path(p).read_text().splitlines() if x.startswith('OPEN ')]
def dig(a):return tuple(a//3**i%3 for i in range(5))
O=parse('FORK-SUPPORT.log');Z=parse('FORK-TARGET.log')
assert len(set(O))==len(O)==104 and sum(2**(a.bit_count()+b.bit_count()) for _,a,b in O)==2544
assert len(set(Z))==len(Z)==104
assert Counter(f for f,_,_ in Z)=={3:28,4:12,7:12,8:12,11:12,12:28}
def norm(f,a,b):
 def swap5(v):return (*v[:3],v[4],v[3])
 a,b=dig(a),dig(b)
 if f in (7,11,12):f,a,b=15^f,b,a
 if f==8:f,a,b=4,swap5(a),swap5(b)
 assert f in (3,4)
 return f,a,b
c=Counter();clean=0
for raw in Z:
 f,a,b=norm(*raw)
 if f==3:
  assert a[0]==a[3]==a[4]==b[1]==b[2]==0 and a[2] and b[3] and b[4]
  if a[1]:assert not b[0]
  else:assert a[2]==2
  q='extra-out-center' if b[0] else 'extra-in-subdivision' if a[1] else 'none'
 else:
  assert a==(0,0,0,2,0) and b[0]==b[3]==0 and b[2] and b[4]
  q='extra-out-subdivision' if b[1] else 'none'
 c[f,q]+=1
 clean+=q=='none'
assert clean==24 and len(Z)-clean==80
for (f,q),d in sorted(c.items()):print(f,q,d)
print('80 open capped signatures after the pure three-bundle analytic proof; no full mixed fork claim')
