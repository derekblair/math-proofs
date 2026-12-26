from itertools import combinations
from functools import reduce
from operator import xor

N=range(16)
B={0,1,2,4,8}
def char(a,x):
    return (-1)**((a&x).bit_count()%2)
n=0
for xy in combinations(sorted(set(N)-B),2):
    S=B|set(xy)
    wt=sum(sum(char(a,s) for s in S)%3!=0 for a in N)*16
    if wt!=160:
        continue
    n+=1
    assert [k for k in (2,4,6) for t in combinations(S,k) if reduce(xor,t)==0]==[4,4,6]
assert n==25
F={0,1,2,3,4,8,12}
assert {x^y for x in F for y in F}==set(N)
assert (441-25)//16==26 and 26//2<16
assert all(15+3*k<60 for k in range(15))
assert sum(char(5,f) for f in F)==-1
print("The 25 two-plane shapes and the projected pair contradiction passed.")
