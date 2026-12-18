"""Exact normal-only six-inflated allocation; argument is pinned low control.py."""
from hashlib import sha256
from pathlib import Path
import sys
pin="a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493"
p=Path(sys.argv[1]); raw=p.read_bytes()
assert sha256(raw).hexdigest()==pin
old="K=(2 if d==k else 1)"
new="K=(2 if d==k or 14<=d<=24 else 1)"
src=raw.decode("utf-8")
assert src.count(old)==1
V={"__name__":"doubled_old_four"}
exec(compile(src.replace(old,new),str(p),"exec"),V)
good,gl,G=V["good"],V["gl"],V["gaussian"]
a=37
b=a-4
assert V["dyadic_parameters"](a+2)[0]==25
Z4=[]
vals=[]
for d in range(14,25):
    e=b-d
    marked_E=sum(G(4,u)*2**(b*u) for u in range(5))
    marked_C=sum(2**(b*u) for u in range(3))
    D=(1+3*2**d+2**(2*d))*marked_E+(3+9*2**d+3*2**(2*d))*marked_C
    Y6=good(d,6,e)
    Z6=2**(6*e)*gl(d)*gl(6)*G(e+6,6)
    assert Y6>=2*D*Z6
    left_old=V["low_term"](a-2,d,None)
    assert left_old==0
    ratio=Y6//(D*Z6)
    vals.append((d,ratio))
    print("SHARED-RANK",d,"E",e,"SIX-RATIO-LOWER-FLOOR-LOG2",ratio.bit_length()-1,"ZERO-DOUBLED-FOUR-RESIDUAL")
low=V["finite"](a)
assert low==(3732,3625,[(10,16)])
print("DOUBLED-LOW",a,low)
print("MIN-SIX-RATIO",min(r for _,r in vals))
print("ALLOCATION",14,24,"MASKED-S",14,20,"CLEAN-RANK",25)
