"""Exact checks for the ideal discrete exposure model."""
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction

def heuristic(start, L, W, c):
    b=[]
    for a in start:
        b.append(max(a,b[-c]+W) if len(b)>=c else a)
    return all(x<=a+L-1 for a,x in zip(start,b))

def brute(start,L,W,c):
    def visit(i, prev):
        if i==len(start):
            return True
        for x in range(start[i],start[i]+L):
            times=sorted((*prev,x))
            if all(sum(u <= v <= u+W-1 for v in times)<=c for u in set(times)) and visit(i+1,times):
                return True
        return False
    return visit(0,())

cases=0; equal=0
for L in range(1,6):
    for m in range(1,7):
        for st in combinations_with_replacement(range(1-L,1),m):
            for W in range(1,6):
                for c in range(1,4):
                    pred=heuristic(st,L,W,c)
                    assert brute(st,L,W,c)==pred,(st,L,W,c)
                    cases+=1
                    if W==L:
                        assert pred==(m<=2*c and max(Counter(st).values())<=c)
                        equal+=1
print("exact greedy vs brute closed-window cases:",cases)
print("exact equal-window closed-form instances:",equal)

C=1088*64
assert [(Fraction(2,1)*C,2*C),(Fraction(2,8)*C,2*C),(Fraction(3,8)*C,C)]==[(139264,139264),(17408,139264),(26112,69632)]
print("reference operation counts: exact")

assert not brute((0,0),8,8,1) and brute((0,0),9,8,1)
print("one-extra-epoch overlap test: exact")
