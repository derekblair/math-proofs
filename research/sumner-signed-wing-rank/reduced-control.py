#!/usr/bin/env python3
from itertools import combinations, permutations, product
from math import factorial
def rankcheck():
    C=0
    for h in range(1,8):
        checked=0
        for s in range(1,h+1):
            for O in combinations(range(h),s):
                for cc in product(*(range(1+o) for o in O)):
                    D=sorted(cc)
                    assert all(d<=h-s+i for i,d in enumerate(D))
                    e=h-s-1; W=2*s+e
                    assert W>=0
                    assert all((W+1-d)//2>=s-i for i,d in enumerate(D))
                    checked+=1
        assert checked==factorial(h+1)-1
        print('rank',h,checked)
        C+=checked
    print('abstract offset/credit profiles',C)
def twin(k):
    step={1,2} if k==5 else {1,2,4}
    # Digraph on base residues and a new twin of 0. 0 or k denotes twins.
    def arc(a,b):
        if (a,b)==(0,k):return True
        if (a,b)==(k,0):return False
        return (b%k-a%k)%k in step
    for arrow in (0,1):
        Q=next(P for P in permutations(range(k+1),k)
              if {P[0],P[-1]}!={0,k} and
              all(arc(P[i],P[i+1])==bool((i+arrow)%2) for i in range(k-1)))
        print('twin',k,arrow,Q)
if __name__=='__main__':
    rankcheck()
    twin(5);twin(7)
