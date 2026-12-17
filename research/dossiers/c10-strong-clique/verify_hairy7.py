"""Independent witness check for the exceptional hairy K7 stock geometry."""
from itertools import combinations,product
from pathlib import Path
C=tuple(range(0,14,2)); L=tuple(range(1,14,2))
def adj(g,x,y): return (g[x]>>y)&1
def verify_cycle(g,path):
    return len(path)==len(set(path))==10 and all(adj(g,a,b) for a,b in zip(path,path[1:]+path[:1]))
def with_ports(g,*ports):
    h=list(g)+[0]*len(ports)
    for x,mask in enumerate(ports,len(g)):
        for y in range(len(g)):
            if mask>>y&1:h[x]|=1<<y; h[y]|=1<<x
    return h
first=Path('charts7.txt').read_text().splitlines()[0]
raw,ts=first.split(';')
g=tuple(map(int,raw.split()[2:]))
assert all(adj(g,i,j)==int((i in C and j in C and i!=j) or i^1==j) for i,j in product(range(14),repeat=2))
assert all(verify_cycle(with_ports(g,(1<<i)|(1<<j)),[14,i,i^1,*[k for k in C if k not in (i^1,j^1)],j^1,j]) for i,j in combinations(L,2))
coremask=sum(1<<i for i in C); rows=[]
for t in ts.split():
    a,p=map(int,t.split(':'))
    assert (a&~coremask).bit_count()<=1
    leaf=p&~coremask
    if leaf:
        assert leaf.bit_count()==1
        i=leaf.bit_length()-1
        assert (a&coremask).bit_count()>=6
        assert all(a>>j&1 for j in C if j!=i^1)
        rows.append((a,i))
for (A,i),(B,_) in product(rows,repeat=2):
    k=i^1
    a=next(x for x in C if x!=k and A>>x&1)
    b,c=tuple(x for x in C if x not in (a,k) and B>>x&1)[:2]
    rem=[x for x in C if x not in (a,b,c,k)]
    p=[i,14,a,*rem,b,15,c,k]
    assert verify_cycle(with_ports(g,A,B),p)
print('single-exterior leaf-pair obstructions',len(tuple(combinations(L,2))))
print('leaf-active contact types',len(rows),'two-exterior ordered witnesses',len(rows)**2)
# Remaining bound for an actual graph in this chart: all but one H-edge touch
# the seven core vertices, and their 21 internal ambient edges are counted twice.
assert all(7*d-20<=9*d-36 for d in range(8,41))
