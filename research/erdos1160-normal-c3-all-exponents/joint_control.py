from pathlib import Path
from fractions import Fraction as F
from sys import argv
here = Path(__file__).resolve().parent
gap = here / 'erdos1160-normal-c3-all-gap-REPLAY.log'
root = here.parent / 'erdos1160-normal-c3-reservoir'
prior = Path(argv[1]) if len(argv)>1 else root / 'erdos1160-normal-c3-reservoir-REPLAY.log'
def rows(path, lo, hi):
    x = {int(r[1]): int(r[4]) for line in path.read_text().splitlines()
         if (r:=line.split()) and r[0]=='FINITE' and lo <= int(r[1]) <= hi}
    assert set(x) == set(range(lo,hi+1))
    return x
small = rows(gap,78,169)
large = rows(prior,170,287)
assert min((*small.values(),*large.values())) == 1402
# Recenter Q(a+2)-movingUpper(a) at a=80, compare exact coefficients.
c3,c2,c1,c0 = F(2,27)-F(133,2048), -F(5,8), -F(8,9)-7, -F(32,27)-7
y=80
coeff=(c3,3*y*c3+c2,3*y*y*c3+2*y*c2+c1,y**3*c3+y*y*c2+y*c1+c0)
assert tuple(z*55296 for z in coeff)==(505,86640,3730176,2025472)
assert min(coeff[:3])>0 and coeff[3]>3
# Tail normal low-demand exponent vs pool lower exponent, with two reserve bits.
b=288
assert b**3+96*b*b-288*b-944>0 and 3*b*b+192*b-288>0
print('JOINT-RESERVE-210-ROWS-MIN-MARGIN-1402-PASS')
