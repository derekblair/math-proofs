from itertools import product,combinations
from collections import Counter
from scout3 import D
from opt4_predicate import test4

def domains():
    points=range(3,198)
    hits=[[s for s in points if D(s+j)] for j in range(3)]
    H=set()
    for a,b,c in product(*hits):
        assert len({a,b,c})==3
        for d in points:
            if d in (a,b,c):continue
            S=tuple(sorted((a,b,c,d)))
            if S[-1]<=25 or S[1]-S[0]==S[2]-S[1]==S[3]-S[2]:continue
            if test4(S): H.add(S)
    return sorted(H)
if __name__=='__main__':
    S=domains()
    for r in S: print(*r)
