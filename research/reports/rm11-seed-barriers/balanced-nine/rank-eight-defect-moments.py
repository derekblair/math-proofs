from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,PIPE
import os
P=Path(__file__).resolve().parent
def fw(a):
    d=1
    while d<len(a):
        for x in range(len(a)):
            if not(x&d):
                u,v=a[x],a[x+d];a[x],a[x+d]=u+v,u-v
        d*=2
    return a
# In the basis furnished by a ten-point zero circuit, Q is the
# complete-graph quadratic. h2=2 would require the two distinct
# active low positions to have xor zero.
q=lambda x:x.bit_count()*(x.bit_count()-1)//2%2
assert sum(map(q,range(256)))==120
A={0,255,*[1<<i for i in range(8)]}
eps=[a//16 for a in fw([1-2*q(x) for x in range(256)])]
H=fw([int(x in A) for x in range(256)])
assert set(map(abs,eps))=={1}
assert all((H[b]+4+2*eps[b])%8==0 for b in range(256))
# The phase congruence uniquely fixes the xor from basis evaluations.
assert all((H[1<<i]+4+2*eps[1<<i])%8==0 for i in range(8))
print('h0=10: hyperbolic type, h2=2 would require equal low positions')
with TemporaryDirectory() as tmp:
    e=str(Path(tmp)/'circuits')
    run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
         str(P/'rank-eight-defect-zero-circuits.cpp'),'-o',e],check=True)
    E={12:['12 zeros wt 136 geometry 4 zero-low phase 0'],
       14:['14 zeros wt 120 geometry 2835 zero-low phase 0',
           '14 zeros wt 136 geometry 3332 zero-low phase 0']}
    for n in (12,14):
        a=run([e,str(n)],stdout=PIPE,text=True,check=True).stdout.splitlines()
        assert a==E[n],a
        print(*a,sep='\n')
