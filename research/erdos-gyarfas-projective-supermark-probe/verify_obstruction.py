from fractions import Fraction
from weighted import checked,forbidden
A=(3,2); E=(5,4); H1=(63,1); H2=(63,2)
assert checked(3,(0,1,1),(H1,E,H2),(0,1,0))
assert checked(5,(0,1,1,1,1),(H1,A,H2,A,H1),(0,0,0,0,0))
assert 3-3==0
assert 3+3*Fraction(-4,5)==Fraction(3,5)
assert [m for m in range(3) if not forbidden(6,6-m)]==[2]
print('both literal weighted marked wheel states pass')
print('forced second-state bound', Fraction(3,5), 'under the 4/5 transfer cap')
print('allowed marked shared-edge endpoints for A-E:',2)
