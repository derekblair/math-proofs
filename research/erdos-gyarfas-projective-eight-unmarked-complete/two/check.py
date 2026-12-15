"""Only exact local palettes and incidence bounds; this is not a graph-map census."""
from itertools import product

TARGETS=(4,8,16)
def lifts(d,j):
    assert 0<=j<=d
    return tuple(x for x in TARGETS if 2*d-j<=x<=3*d-2*j)

palette=lambda d:tuple(j for j in range(min(8,d)+1) if not lifts(d,j))
assert [palette(d) for d in range(3,10)]==[
 (1,3),(3,),(0,1,4,5),(2,3,6),(3,4,5,7),(5,6,7),(0,1,6,7,8)]
forbidden={
 4:[0,1,2], # T/T boundary.
 5:[3], # Q/T
 6:[1,4,5], # Q/Q, P/T
 7:[2,6], # B2/B6 with T, Q with P4/P5
 8:[3,4], # B3 + both T, H3/H4 with T, Q+B
 9:[2,3,4,5], # Q+B3+T, P+B, Q+H, R5+T
 10:[4,5,6,7], # same A-pair, octagon restrictions, Q+H5+T
 11:[6,7], # B2/B3+H5, P1+R6
 12:[8], # H5+H5
}
for d,js in forbidden.items():
    assert all(lifts(d,j) for j in js)
assert all(lifts(8,j) for j in range(5))

def upper(Q,I,B,a=0,S=0,R=0):
    return -4+8*Q+2*(I+a+B)-S-4*R
def budget(rhs):
    return [(m,E) for m in range(9) for E in range(25)
            if 7*m+3*E<=rhs and (m or E==0)]
assert (2,2) not in budget(upper(2,2,0,a=1))
assert (2,2) not in budget(upper(1,2,4))
assert all(m<=1 for m,E in budget(upper(1,2,3,S=1)))
assert all(m<=1 for m,E in budget(upper(1,2,1,a=1)))
assert all(m==0 for m,E in budget(upper(0,2,2)))
assert all(m==0 for m,E in budget(upper(0,0,0,a=3)))
assert (1,0) in budget(upper(0,2,6,R=1))
assert all(m<=1 and (m==0 or E==0) for m,E in budget(upper(0,2,6,R=1)))
assert all(m==0 for m,E in budget(upper(0,0,6,R=1)))

def cap_I(beta,n=6):
    return min(2,2*(n-beta))
assert max(b+i for beta in range(7) for b in range(3*beta//2+1)
           for i in range(cap_I(beta)+1))==9
for beta,S in product(range(7),range(7)):
    for B,I in product(range(3*beta//2+1),range(cap_I(beta)+1)):
        for m,E in budget(upper(0,I,B,S=S)):
            assert m<=2
            if m==2:
                assert S==E==0

pair_total=max(a+b+o+i for a,b,o in product(range(1,3),range(1,3),range(3))
               for i in range((0 if o else 2)+1))
assert pair_total==6 and (1,1) not in budget(upper(0,0,pair_total))

H5_both=max(a+b+i for a in range(4)
            for beta in [0,2,3] for i in range(cap_I(beta,3)+1)
            for b in range(1+{0:0,2:2,3:4}[beta]))
assert H5_both==7 and (1,1) not in budget(upper(0,0,H5_both,S=1))
H5_one=max(a+o for a in range(5) for o in range(1,3))
assert H5_one==6 and (1,1) not in budget(upper(0,0,H5_one,S=1))
assert upper(0,0,1)==-2 # B6 branch.
print('T=2: face palettes,',sum(map(len,forbidden.values())),
      'specific lift tests, exact local budgets and pair/slot upper bounds verified.')
