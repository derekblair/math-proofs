from itertools import product
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
import os

def q(x):
    return ((x&3)==3)^((x&12)==12)^((x&48)==48)^bool(x&1)^bool(x&2)
def b(x,y): return q(x)^q(y)^q(x^y)
def ch(x): return 1-2*x
def fw(L,a): return sum(x*ch((j&a).bit_count()%2) for j,x in enumerate(L))

S=(0,1,4,5,16,17,20,21)
assert all(not b(x,y) for x in S for y in S)
Y=[-8+ch(q(x))*sum(-ch(q(z)^b(x,z)) for z in S) for x in range(64)]
assert Counter(Y)=={-8:56,0:8}

U=defaultdict(set)
for active in (0,1):
    for L in product((-12,-4,4,12) if active else (-8,0,8),repeat=4):
        H=[fw(L,j) for j in range(4)]
        assert not any(x%8 for x in H)
        U[active,abs(H[0])//4].add((
            L.count(0)+2*(L.count(4)+L.count(-4)),L.count(0),
            tuple(sorted(abs(x)//4 for x in H[1:]))))

passed=Counter()
for s in product((1,-1),repeat=7):
    J=[abs(sum(z*ch(b(x,a)) for x,z in zip(S,(1,*s)))) for a in range(64)]
    for v in range(64):
        types=Counter((int(q(x^v)),j) for x,j in enumerate(J))
        c=sum(min((c for c,h,p in U[typ]),default=100)*n for typ,n in types.items())
        if c<=12:
            F=[x for x,j in enumerate(J) if j==8]
            assert len(F)==8 and all((a^b^c) in F for a,b,c in product(F,repeat=3))
            passed[tuple(sorted(types.items())),c]+=1
assert passed=={((((0,0),24),((0,8),4),((1,0),32),((1,8),4)),8):448}
assert U[0,0]=={(0,0,(0,0,8)),(2,2,(0,4,4)),(4,4,(0,0,0))}
assert U[0,8]=={(0,0,(0,0,0))}
assert U[1,8]=={(2,0,(4,4,4)),(4,0,(0,0,4))}
assert {p for c,h,p in U[1,0] if c==0}=={(0,0,12)}
# At least two singular zeros cost two, so none of the four units of
# budget beyond the mandatory eight can be spent in an active j=0 sector.
assert all(c==0 or c>=4 for c,h,p in U[1,0])
# The two integers count magnitude-eight and magnitude-four entries in all three rows.
assert max((24-2)+16,(24-1)+12)==38

with TemporaryDirectory() as temp:
    root=Path(__file__).resolve().parent
    exe=str(Path(temp)/'placement')
    run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
         str(root/'rank-six-144-t8-flat-placement.cpp'),'-o',exe],check=True)
    out=run([exe,'12','6'],stdout=PIPE,text=True,check=True).stdout.splitlines()
    assert len(out)==12 and all(s.startswith(f'k {j}:') for j,s in enumerate(out,1))
    assert out[-1]=='k 12: 148764352 tried 9278115 Fourier replays'
print('Flat, 36 lows: 448 scalar profiles, zero U placements through support 12.')
