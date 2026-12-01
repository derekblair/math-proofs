"""Exact joint normal and S3 six-inflated allocation; argument is pinned low control.py."""
from hashlib import sha256
from pathlib import Path
import sys
from math import comb
pin="a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493"
p=Path(sys.argv[1]); raw=p.read_bytes()
assert sha256(raw).hexdigest()==pin
old="K=(2 if d==k else 1)"
new="K=(2 if d==k or 13<=d<=24 else 1)"
src=raw.decode("utf-8")
assert src.count(old)==1
V={"__name__":"doubled_old_four"}
exec(compile(src.replace(old,new),str(p),"exec"),V)
good,gl,G=V["good"],V["gl"],V["gaussian"]
a=37
b=a-4
assert V["dyadic_parameters"](a+2)[0]==25
R=0
for d in range(13,25):
    e=b-d
    marked_E=sum(G(4,u)*2**(b*u) for u in range(5))
    marked_C=sum(2**(b*u) for u in range(3))
    D=(1+3*2**d+2**(2*d))*marked_E+(3+9*2**d+3*2**(2*d))*marked_C
    M=(1+256*(2**d-1))*D
    n=d*(d+1)//2
    denom=gl(d)*gl(6)*G(e+6,6)
    all_funded=[]
    for c in range(e+1):
        if good(d,6,c)>=2*M*2**(6*c)*denom:all_funded.append(c)
    cut=max(all_funded,default=-1)
    assert all_funded==list(range(cut+1))
    assert cut==({13:7,14:17}.get(d,e))
    badcore=sum(G(n,c)*2**((e-c)*(n+min(comb(c,2),d*c))+d*comb(e-c,2)) for c in range(cut+1,e+1))
    high=M*badcore
    R+=high
    left_old=V["low_term"](a-2,d,None)
    assert (left_old.bit_length()==2488 if d==13 else left_old==0)
    print("SHARED-RANK",d,"E",e,"FOUR-RESIDUAL-BITS",left_old.bit_length(),"SIX-CUTOFF",cut,"HIGH-C-BITS",high.bit_length())
low=V["finite"](a)
assert low==(3732,3625,[(10,16)])
print("DOUBLED-LOW",a,low)
assert R.bit_length()==3131
print("COMBINED-HIGH-C-LEFTOVER",R.bit_length())
print("ALLOCATION",13,24,"NORMAL-MASKED-S",14,20,"S3-MASK","s-rr>=13 and s+5<=24","CLEAN-RANK",25)
