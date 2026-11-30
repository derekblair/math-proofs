"""Independent finite control; does not replace the graph/topology proof."""
from itertools import product

def dist(d,a,b):
    return min((a-b)%d,(b-a)%d)
opt = {tuple(dist(d,u^(i), (k+(v^j))%d)
             for u,v in product(range(2),repeat=2))
       for d in (5,6,7) for k in range(1,d)
       for i,j in product(range(2),repeat=2)}
assert len(opt)==18
assert max(map(sum,opt))==11
assign=list(product(range(2),repeat=3))
def walk(I,b):
    return sum(I[s][2*b[s]+b[(s+1)%3]] for s in range(3))
assert max(min(walk(I,b) for b in assign) for I in product(opt,repeat=3))==8
w={5:20,6:34,7:0}
assert max(sum(w[d] + 34*(d-2) for d in ds) for ds in product(w,repeat=3))==510
assert max(n for n in range(0,70,2) if 5*n+70<=510-6*34)==46
print("18 local endpoint matrices; all 5832 triples; extrema distance sum 11, walk 8, order 46")
