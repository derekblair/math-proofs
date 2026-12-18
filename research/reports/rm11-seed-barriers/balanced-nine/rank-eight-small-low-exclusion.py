from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import os

P=Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    cmd=str(Path(tmp)/'ternary')
    run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
         str(P/'rank-eight-ternary-weights.cpp'),'-o',cmd],check=True)
    expected={(9,7):(12,198),(9,8):(1,171),(11,7):(16320,206),
              (11,8):(452,197),(13,7):(231390784,232),(13,8):(5503776,211)}
    for (m,r),(n,hi) in expected.items():
        lines=run([cmd,str(m),str(r)],stdout=PIPE,text=True,check=True).stdout.splitlines()
        assert lines[0]==f'rank {r} leaves {n}'
        W=set(map(int,lines[1].split()));assert max(W)==hi
        # Weight bounds from both residue types; the larger
        # budget contains the smaller one.
        admissible_widths={256-s for s in W if 0<=256-s<=49-m and (r==8 or 256-s>=32)}
        assert not admissible_widths,(m,r,W)
    print('Odd low counts 9, 11 and 13 excluded in ranks 7 and 8.')

# Affine rank 8 forces one or more points in both cosets
# of the hyperplane supplied by a two-point flip set.
assert max(k*(k-1)//2+(17-k)*(16-k)//2 for k in range(1,17))==120<127
# A four-point affinely independent flip set has ternary
# Walsh support 160; an affine plane has support 64.
from itertools import product
assert sum((1+sum(x))%3!=0 for x in product((-1,1),repeat=3))*32==160
# A rank-eight support projects onto an affine spanning set
# in the plane quotient. Each occupancy pattern below is the
# only way to cover at least 63 nonzero differences in H.
patterns=set()
for a in range(16):
 for b in range(a+1):
  for c in range(b+1):
   d=15-a-b-c
   if 0<=d<=c and c>0 and sum(x*(x-1)//2 for x in (a,b,c,d))>=63:
    patterns.add((a,b,c,d))
assert patterns=={(13,1,1,0),(12,2,1,0),(12,1,1,1)}
print('Half-distance at most 174; at 174 only (m,w)=(19,0) remains.')

# Independent tiny unsigned Fourier-support census for the
# five- and seven-point flip masks at d=172.
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/'shapes')
    run(['c++','-O3','-std=c++20',str(P/'rank-six-144-affine-shapes-up-to24.cpp'),'-o',exe],check=True)
    expect={5:176,7:136}
    for k in (5,7):
        best=256
        for r in range((k-1).bit_length(),k):
            B={1|sum(1<<(1<<i) for i in range(r))}
            for j in range(r+2,k+1):
                A={s|1<<x for s in B for x in range(1<<r) if not s>>x&1}
                raw=run([exe,str(1<<r)],input=''.join(f'{s} 0\n' for s in sorted(A)),
                        stdout=PIPE,stderr=PIPE,text=True,check=True).stdout
                B={int(l.split()[0]) for l in raw.splitlines()}
            for x in B:
                S=[i for i in range(1<<r) if x>>i&1]
                a=sum((k-2*sum((d&s).bit_count()%2 for s in S))%3!=0 for d in range(1<<r))
                best=min(best,a<<(8-r))
        assert best==expect[k]
        m=22-k
        assert m*(m-1)//2 < best-1
assert 21*20//2 <255 and 19*18//2<191
print('Half-distance 172 is excluded for both types.')
