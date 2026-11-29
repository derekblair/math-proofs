"""Independent literal-table and graph-cut checks."""
from functools import cache
from itertools import combinations
from random import Random
from pathlib import Path
import sys
D=Path(__file__).resolve().parent

def unpack(parts):
 return {64*j+i for j,u in enumerate(parts) for i in range(64) if u>>i&1}
def parse(ln):return tuple(int(x,16) for x in ln.split())
def variants():
 for l in (Path(sys.argv[1])).read_text().splitlines():
  if not l.startswith("total "):yield unpack(parse(l))
E={sum(1<<i for i in uv if i<4) for uv in combinations(range(5),2)}
T=list(variants())
assert len(T)==3796 and len({frozenset(s) for s in T})==3796 and {0} in T
for s in T:
 assert s and len(s)<256
 assert {(x ^ (x>>4)) for x in s}==s
 assert all(sum(x//16==u for x in s)<16 for u in range(16))
 assert all(sum(x%16==u for x in s)<16 for u in range(16))
 if len(s)%4==0:
  for v in E:
   assert not all((x ^ v) in s and (x ^ (v<<4)) in s for x in s)

def maxify(A):return {a for a in A if not any(a!=b and a[0]<=b[0] and a[1]<=b[1] for b in A)}
FP=[set()]+[{(i,j)} for i in range(5) for j in range(5) if abs(i-j)<=1]+[{(i,i+1),(i+1,i)} for i in range(4)]
assert len(FP)==18
ghosts=[]
for ln in (D/'GHOSTS.txt').read_text().splitlines():
 parts=parse(ln); assert len(parts)==40
 a,b=unpack(parts[:4]),unpack(parts[4:8]);assert a.isdisjoint(b)
 ac={x//16 for x in a};av={x%16 for x in a}
 assert any({u*16+v for v in range(16)}<=a for u in ac)
 assert any({u*16+v for u in range(16)}<=a for v in av)
 assert all(any(a+c>=4 and b+d>=4 for a,b in FP[i] for c,d in FP[j])
            for i,j in zip(parts[9:24],parts[25:40]))
 q={x^y for x in a for y in b}
 for u in E:assert q | {d^u for d in q}|{d^(16*u) for d in q}|{d^(17*u) for d in q}==set(range(256))
 ghosts.append((len(a),len(b)))
assert ghosts==[(254,2),(252,4),(252,2),(254,1),(255,1),(254,1),(254,1),(248,4),(248,8)]

@cache
def cut(tree,M):
 if isinstance(tree,int):return int(M>>tree&1)
 a,b=tree
 return min(4,cut(a,M)+cut(b,M),1+cut(a,31^M)+cut(b,31^M))

def brute(tree,M):
 edges=[];inner=0
 def build(t):
  nonlocal inner
  if isinstance(t,int):return ('mark',t)
  i=('internal',inner);inner+=1
  for x in t:edges.append((i,build(x)))
  return i
 edges.append((('parent',0),build(tree)))
 def side(t,P):
  if t[0]=='parent':return 0
  if t[0]=='internal':return (P>>t[1])&1
  return (M>>t[1])&1
 return min(4,min(sum(side(u,P)!=side(v,P) for u,v in edges) for P in range(1<<inner)))
R=Random(381)
def shape(n):
 if n==1:return R.randrange(5)
 k=R.randrange(1,n)
 return shape(k),shape(n-k)
for n in range(1,8):
 for _ in range(40):
  t=shape(n)
  for m in range(32):assert abs(cut(t,m)-cut(t,31^m))<=1 and cut(t,m)==brute(t,m)
print('Independent audit: 3796 thin input profiles, 9 literal survivors, 8960 graph-cut checks PASS')
