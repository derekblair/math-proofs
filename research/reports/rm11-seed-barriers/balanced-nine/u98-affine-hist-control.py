from itertools import permutations
def span(b):
 r={0}
 for x in b:r|={y^x for y in r}
 return r
def coor(x,b):
 for m in range(32):
  y=0
  for j,t in enumerate(b):
   if m>>j&1:y^=t
  if y==x:return m
def image(m,b):
 y=0
 for j,t in enumerate(b):
  if m>>j&1:y^=t
 return y
J={i for i in range(32) if 0x360101c8>>i&1}
H={i for i in range(32) if 0x9006c442>>i&1}
base=sorted(J)[0];tail=[]
for x in sorted(J):
 if x^base not in span(tail):tail.append(x^base)
assert len(tail)==5
S=[coor(x^base,tail) for x in J]
for t,*rest in permutations(H,6):
 B=[y^t for y in rest]
 if len(span(B))!=32:continue
 if {t^image(m,B) for m in S}==H:
  print('u92 J9 to u98 H9',base,tail,t,B)
  break
else: raise AssertionError("not equivalent")
