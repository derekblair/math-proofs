from itertools import product
from functools import cache
B=(0,2,1,3); C=(0,3,1,2)
def vals(v):
 a,b=v&3,v>>2;return (a,b,1^a^b)
def put(w):return w[0]+4*w[1]
def act(v,p):return put(tuple(p[c]for c in vals(v)))
def period(P):
 for i,j in ((0,1),(0,2),(1,2)):
  l=sum(1<<(2*k)for k in (i,j)if k<2)
  if all(v^l in P and v^(l+l) in P for v in P):return True
 return False
def mono(m):
 p=(1<<(2*m))&15
 return frozenset({p}),tuple((s>>m)&1 for s in range(8))
@cache
def fork(x,y):
 A,a=x;B0,b=y
 Q=frozenset(act(v,B)^act(w,C) for v,w in product(A,B0))|frozenset(act(v,C)^act(w,B) for v,w in product(A,B0))
 T=tuple(min(4,a[i]+b[i],1+a[7^i]+b[7^i])for i in range(8))
 return Q,T
S={mono(i) for i in range(3)}
while True:
 T=S|{z for x,y in product(S,repeat=2)if not period((z:=fork(x,y))[0])}
 print(len(S),len(T))
 if T==S:break
 S=T
from collections import Counter
print(Counter(sum(a[1<<i]>0 for i in range(3))for f,a in S))
print(Counter(len(f)for f,a in S))
from pathlib import Path
R=sorted((sum(1<<q for q in f),c)for f,c in S)
Path('TABLE3.txt').write_text('\n'.join(f'{f:04x} '+''.join(map(str,c))for f,c in R)+'\n')
Path('TableRows.txt').write_text(',\n'.join(f'  ⟨{f}, {list(c)}⟩'for f,c in R)+'\n')
