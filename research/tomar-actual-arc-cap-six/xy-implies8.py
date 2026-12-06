from itertools import permutations,combinations
from pathlib import Path
from collections import Counter
A=[0, 0, 0, 0, 8, 16, 32, 64, 3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 7, 73, 49, 42, 82, 28, 100, 56, 88, 104, 112, 27, 99, 45, 85, 78, 54]
B=[0, 0, 0, 0, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 7, 11, 13, 14, 112, 176, 208, 224, 51, 195, 60, 204, 85, 165, 90, 170, 153, 105, 150, 102]
trim=[b>>1 for b in B]
for p in permutations(range(7)):
    pp=[sum((x>>i&1)<<p[i]for i in range(7))for x in trim]
    if Counter(A)==Counter(pp):break
else:raise AssertionError("charts not equivalent")
pi={i:(i if not b else pp.index(b))for i,b in enumerate(A)}
assert set(pi.values())==set(range(40))
def okay(q,labels,n):
    c=[sum(bool(labels[x]&1<<i)for x in q)for i in range(n)]
    return all(t in (1,4)for t in c) and c.count(4)<=2
n=0; miss=[]
for q in combinations(range(40),4):
    a=okay(q,A,7)
    b=okay([pi[i]for i in q],B,8)
    if a!=b:miss.append(q)
    n+=a
print('plane permutation',p,'7/8 plane chart vertices matching',sorted(pi.items()))
print('allowed raw lines',n,'disagreements',len(miss))
assert not miss
