from opt4_predicate import pow2,test4
from sys import argv
A=[]
for a in range(1,198):
 for d in range(1,(197-a)//3+1):
    S=(a,a+d,a+2*d,a+3*d)
    # Either an actual terminal edge (length 1) or an absent edge
    # permitting the smaller +1 repair.
    if not any(pow2(v) for v in S):continue
    if a==1:
     if 3 in S:continue
    elif not any(pow2(v+1) for v in S):continue
    if test4(S):A.append(S)
assert len(A)==20
from collections import Counter
assert Counter(S[1]-S[0] for S in A)=={1:17,5:2,11:1}
B=[S for S in A if S[0]!=1 and (S[1]-S[0]!=1 or S[-1]<=39)]
assert len(B)==13 and sorted(S[-1] for S in A if S[0]!=1 and S not in B)==[64,65,66,128,129,130]
for S in (A if '--raw' in argv else B):print(*S)
