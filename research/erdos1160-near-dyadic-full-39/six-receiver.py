"""Exact joint normal and S3 six-inflated allocation; argument is pinned low control.py."""
from hashlib import sha256
from pathlib import Path
import sys,ast
from math import comb
pin="a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493"
p=Path(sys.argv[1]); raw=p.read_bytes()
npath=Path(sys.argv[2])
normal_pin="0145e2f955347fe0635699a8c01ff3ff9a2ed8b647867d8e7288e394f5b8a326"
need=npath.read_bytes()
assert sha256(need).hexdigest()==normal_pin
normal_src=need.decode("utf-8")
assert normal_src.count("\nBY={}\n")==1
checked=0
def power(base,exp):
    global checked
    assert type(base) is int and type(exp) is int and exp>=0
    checked+=1
    return pow(base,exp)
class Powers(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if isinstance(node.op,ast.Pow):
            return ast.copy_location(ast.Call(func=ast.Name(id="power",ctx=ast.Load()),args=[node.left,node.right],keywords=[]),node)
        return node
N39={"__name__":"weighted_normal_definitions","power":power}
tree=Powers().visit(ast.parse(normal_src.split("\nBY={}\n")[0]))
exec(compile(ast.fix_missing_locations(tree),str(npath),"exec"),N39)
pureweighted=N39["pureweighted"]
assert sha256(raw).hexdigest()==pin
old="K=(2 if d==k else 1)"
new="K=(2 if d==k or 10<=d<=26 else 1)"
src=raw.decode("utf-8")
assert src.count(old)==1
V={"__name__":"doubled_old_four"}
exec(compile(src.replace(old,new),str(p),"exec"),V)
good,gl,G=V["good"],V["gl"],V["gaussian"]
a=39
b=a-4
assert V["dyadic_parameters"](a+2)[0]==27
R=0
for d in range(10,27):
    e=b-d
    marked_E=sum(G(4,u)*2**(b*u) for u in range(5))
    marked_C=sum(2**(b*u) for u in range(3))
    D=(1+3*2**d+2**(2*d))*marked_E+(3+9*2**d+3*2**(2*d))*marked_C
    M=(1+256*(2**d-1))*D
    n=d*(d+1)//2
    denom=gl(d)*gl(6)*G(e+6,6)
    all_funded=0
    badcore=0
    for c in range(e+1):
        for z in range(e+1):
            if good(d,6,c)>=2*M*2**(6*c)*gl(d)*gl(6)*G(z+6,6):
                all_funded+=1
                continue
            k=e-c;j=e-z
            by_c=G(n,c)*2**(k*(n+min(comb(c,2),d*c))+d*comb(k,2))
            by_z=pureweighted(d,j,d,n,z)
            badcore+=min(by_c,by_z)
    high=M*badcore
    R+=high
    left_old=V["low_term"](a-2,d,None)
    print("SHARED-RANK",d,"E",e,"FOUR-RESIDUAL-BITS",left_old.bit_length(),"SIX-BINS-FUNDED",all_funded,"HIGH-CZ-BITS",high.bit_length())
low=V["finite"](a)
assert low==(4370,4160,[(10,15),(11,18)])
print("DOUBLED-LOW",a,low)


assert R.bit_length()==3995
print("COMBINED-HIGH-CZ-LEFTOVER",R.bit_length())
print("ALLOCATION",10,26,"NORMAL-MASKED-S",12,22,"S3-MASK","s-rr>=10 and s+5<=26","CLEAN-RANK",27)
print("WEIGHTED-Z-CHECKED-INTEGER-POWERS",checked)
