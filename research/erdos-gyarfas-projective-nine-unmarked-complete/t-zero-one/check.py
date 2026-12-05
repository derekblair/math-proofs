from itertools import product, combinations_with_replacement
from math import comb

def lifts(d,j):
    assert 0<=j<=d
    return any(2*d-j<=x<=3*d-2*j for x in (4,8,16))
A=lambda d:tuple(j for j in range(min(9,d)+1) if not lifts(d,j))
assert [A(d) for d in range(3,10)]==[
 (1,3),(3,),(0,1,4,5),(2,3,6),(3,4,5,7),(5,6,7),(0,1,6,7,8,9)]
assert tuple(j for j in A(10) if j<=7)==(0,1,2,3)
tests={4:(0,1,2),5:(3,),6:(1,4,5),7:(2,6),8:(3,4,8),
       9:(2,3,4,5),10:(4,5,6,7),11:(6,7,8),12:(8,9)}
assert all(lifts(d,j) for d,js in tests.items() for j in js)

pairs=list(combinations_with_replacement([(6,3),(7,5),(8,6),(8,7)],2))
for ((d,u),(e,v)) in pairs:
    if u+v>=12:continue
    assert all(lifts(d+e-3,u+v-2-s) for s in range(2))
# Check D' for five/six P4 (only use abstract multiplicity capacities).
for h in (5,6):
    occ=[o for o in combinations_with_replacement(range(4),8) if sum(o)==4*h]
    possible={(o,sum(comb(j,2) for j in o),a)
              for o in occ for a in range(comb(h,2)+1)
              if 0<=sum(comb(j,2) for j in o)-a<=3*h//2
              and 0<=2*a-sum(comb(j,2) for j in o)<=h//2}
    if h==5:assert possible=={((2,2,2,2,3,3,3,3),16,9)}
    else:assert not possible
# Slot+dual envelopes for the low counts and 2-square cases.
D=lambda q,b,s,r,i,a:-12+8*q+2*b-s-4*r+2*i+2*a
D0=lambda h4,h5,a,s,r:14-4*h4-5*h5+2*a-4*s-9*r
for h in range(1,5):
    assert max(D0(h,0,comb(h,2),1,0),D0(h,0,comb(h,2),0,1))<7
    if h<4:assert -14+h*(h-1)+4*h<6
assert {(a,i,b) for a,i,b in product(range(7),range(2),range(9))
        if -15+i+2*a+b>=6}=={(6,1,8)}
for t in (1,2,3):
    assert D(0,(19-4*t)//2,0,0,int(t<3),comb(t+1,2))<=6
assert D(0,1,0,0,0,10)==10
assert D(2,2,0,0,1,1)==12 and D(2,0,0,0,0,3)==10
assert D(2,2,0,0,1,0)==10
print('Nine-U T=1 Q=0/2: palettes, exact corner pairs, overlap spectra, and degree budgets pass.')
