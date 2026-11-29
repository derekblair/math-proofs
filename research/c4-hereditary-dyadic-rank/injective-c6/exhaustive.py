from itertools import combinations
from replay import gen,count6,brute6
def graph6(s):
    a=[ord(c)-63 for c in s.strip()]
    n=a.pop(0)
    bits=[(z>>j)&1 for z in a for j in reversed(range(6))]
    return gen(n,((i,j) for (i,j),b in zip(((i,j) for j in range(n) for i in range(j)),bits) if b))
L=[graph6(s) for s in open('N6.g6') if s.strip()]
assert len(L)==156
for G in L:
    assert count6(G)==brute6(G)
# Connected 16-vertex hierarchy with one-sided rank-five root;
# the diagonal matchings force full adjacency rank ≥ 16−2·5.
def rank(R):
    B={}
    for row in R:
        while row:
            k=row.bit_length()
            if k not in B:B[k]=row;break
            row^=B[k]
    return len(B)
s=8
M=(1,2,4,8,16,5,11,31)
H=gen(2*s,[(i,i+1) for i in range(0,2*s,2)]+
      [(i,s+j) for i in range(s) for j in range(s) if M[j]>>(i%5)&1])
assert rank(M)==5
actual=rank(sum(1<<x for x in N) for N in H)
assert actual>=2*s-10
assert count6(H)==brute6(H)
print("PASS all 156 unlabeled six-vertex hosts and exact 16-vertex hierarchical fixture; GF2 ranks 5/",actual,sep="")
