"""Exact factor-eight old-four and variable-fiber six receipts for 46..54."""
from hashlib import sha256
from pathlib import Path
from math import comb
import ast,sys
old=Path(sys.argv[1]).read_bytes(); normal=Path(sys.argv[2]).read_bytes()
assert sha256(old).hexdigest()=="a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493"
assert sha256(normal).hexdigest()=="0145e2f955347fe0635699a8c01ff3ff9a2ed8b647867d8e7288e394f5b8a326"
src=old.decode()
assert src.count("K=(2 if d==k else 1)")==1
V={"__name__":"pinned_factor_eight"}
exec(compile(src.replace("K=(2 if d==k else 1)","K=8"),sys.argv[1],"exec"),V)
for a in range(46,55):
 goal,bits,marks=V["finite"](a)
 print("OLD",a,goal,bits,marks,flush=True)
seen=0
def power(a,b):
 global seen
 assert type(a) is int and type(b) is int and b>=0,(a,b)
 seen+=1
 return pow(a,b)
class Powers(ast.NodeTransformer):
 def visit_BinOp(self,node):
  self.generic_visit(node)
  if isinstance(node.op,ast.Pow):return ast.copy_location(ast.Call(func=ast.Name(id="power",ctx=ast.Load()),args=[node.left,node.right],keywords=[]),node)
  return node
text=normal.decode()
assert text.count("\nBY={}\n")==1
W={"__name__":"pinned_weighted","power":power}
exec(compile(ast.fix_missing_locations(Powers().visit(ast.parse(text.split("\nBY={}\n")[0]))),sys.argv[2],"exec"),W)
F=W["pureweighted"];good=V["good"];gl=V["gl"];G=V["gaussian"]
for a in range(46,55):
 b=a-4
 for d in range(10,17):
  e=b-d;n=d*(d+1)//2;u=1<<d
  E=sum(G(4,j)*(1<<(b*j)) for j in range(5))
  T=sum(1<<(b*j) for j in range(3))
  M=(1+256*(u-1))*((1+3*u+u*u)*E+(3+9*u+3*u*u)*T)
  coeff=8*M*gl(d)*gl(6)
  H=0
  kc,lc=V['dyadic_parameters'](a+2)
  goal=lc*kc*(kc+1)//2-kc*kc-lc*lc-1
  for c in range(e+1):
   Y=good(d,6,c);k=e-c
   byc=G(n,c)*(1<<(k*(n+min(comb(c,2),d*c))+d*comb(k,2)))
   for z in range(e+1):
    j=e-z
    if Y>=coeff*(1<<(6*c))*G(z+6,6):continue
    H+=byc if (M*byc).bit_length() < goal-30 else min(byc,F(d,j,d,n,z))
  print("R2",a,d,(M*H).bit_length(),flush=True)
print("WEIGHTED INTEGER POWERS",seen,flush=True)
