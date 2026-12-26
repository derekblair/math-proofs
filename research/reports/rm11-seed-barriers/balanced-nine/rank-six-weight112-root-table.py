"""Rebuild the small-root census used by the weight-112 endgame."""
from pathlib import Path
import tempfile,subprocess
from itertools import product
from collections import Counter
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/'census'
    subprocess.run(['c++','-O3','-std=c++20',str(root/'radical-weight-energy-by-rank.cpp'),'-o',str(exe)],check=True)
    weights={}
    for k in range(4,13):
        for r in range(0,min(6,k-1)+1):
            out=subprocess.check_output([str(exe),str(k),str(r)],text=True).splitlines()
            lines=[x for x in out if x and not x.startswith(('rank ','energy '))]
            weights[k,r]={int(y)//4 for x in lines for y in x.split()}
    S=set()
    for t,ms in ((8,(16,20)),(10,(18,)),(12,(16,))):
        for m in ms:
            for w in range(t//2+1):
                z=t-2*w;k=z+w
                for r in range(0,min(6,k-1)+1):
                    for n in weights[k,r]:
                        if n<=m:S.add((t,m,z,w,r,n))
    assert S=={
        (8,16,0,4,2,16),(8,20,0,4,2,16),
        (8,16,8,0,3,8),(8,20,8,0,3,8),(8,20,8,0,4,20),
        (10,18,6,2,3,8),(10,18,10,0,4,16),
        (12,16,4,4,3,8),(12,16,8,2,4,16),
        (12,16,12,0,4,12),(12,16,12,0,5,12)}
    print('root regimes',len(S))
# Independently list all rank-four, six-point signed spectra in dimension
# five whose centered inverse has weight twelve. Only one normalized
# support and sign can occur (after coordinate permutations).
from itertools import combinations
W=lambda j,a:(-1)**((j&a).bit_count()%2)
forms=[]
for c in range(16):
    if c.bit_count()<2:continue
    for s in (-1,1):
        x=[sum(W(j,a) for j in (0,1,2,4,8))+s*W(c,a) for a in range(32)]
        if sum(y%3!=0 for y in x)==12:forms.append((c,s))
assert forms==[(15,-1)]
print('rank-four six-term form',forms)
