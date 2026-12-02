from itertools import product
from pathlib import Path
C=lambda z: -((-z)//2)
checks=0
for A,B in product(range(21),repeat=2):
    p=2*A;q=A+B
    for t in range(1,A+1):
        for l in range(p-2*t,p):
            assert C(2*q+1-l)-(p+1-l)-B>=-t
            checks+=1
    for t in range(1,B+1):
        for r in range(p+2,p+2+2*t):
            assert C(r)-(r-p)-A>=-t
            checks+=1
    for i in range(1,A+1):
        assert C(2*i-2)>=(i-1)
    for j in range(1,B+1):
        assert C(2*q+1-(2*A+1+2*j))>=B-j
print('nested positional inequalities',checks)
# Tiny abstract score consistency; no tournament or tree census.
Z=set(range(2,9));W=set(range(9,18));c=0;d=1
In={c:Z,d:W|{c}};Out={c:W|{d},d:Z}
assert all(min(len(In[v]),len(Out[v]))>=7 for v in [c,d])
assert In[c]==Out[d] and len(In[c])<2*(3+1)
print('both pivots pass individual queue scores, but shared body pool',len(Z),'needs',8)
