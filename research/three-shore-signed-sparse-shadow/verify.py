from count import count, brute
from random import Random
from itertools import combinations

def random_controls():
    r=Random(37)
    for i in range(200):
        k=r.randrange(1,4); nr=r.randrange(1,7); nl=r.randrange(0,7)
        t=[r.randrange(1<<k) for _ in range(nr)]
        l=[(r.randrange(k),{j for j in range(nr) if r.randrange(4)==0}) for _ in range(nl)]
        a=r.randrange(1,5); b=r.randrange(1,4)
        e={(s,j) for s in range(a) for j in range(b) if r.getrandbits(1)}
        induced=bool(i%2)
        v=count(k,t,l,a,b,e,induced); w=brute(t,l,a,b,e,induced)
        assert v==w,(i,v,w,k,t,l,a,b,e,induced)

def binary_controls():
    for mask in range(64):
        adjacency=[{j for j in range(3) if mask>>(3*i+j)&1} for i in range(2)]
        pattern={(i,j) for i in range(2) for j in adjacency[i]}
        for t in ([0,0,0],[0,1,0],[1,1,1]):
            R=[(0,{j for j in range(3) if bool(t[j]) != (j in adjacency[i])}) for i in range(2)]
            for induced in (False,True):
                v=count(1,t,R,2,3,pattern,induced)
                assert v==brute(t,R,2,3,pattern,induced)

def subdivision_controls():
    # Every C6 in the incidence subdivision is induced and unique per triangle.
    e={(i,j) for i in range(3) for j in range(3) if i!=j}
    sup=list(combinations(range(4),2))
    for mask in range(64):
        G={uv for i,uv in enumerate(sup) if mask>>i&1}
        want=6*sum(all(x in G for x in combinations(T,2)) for T in combinations(range(4),3))
        # Choice of pattern rows corresponds to the edge omitting its index.
        left=[(0,set(x)) for x in sorted(G)]
        for induced in (False,True):
            assert count(1,[0]*4,left,3,3,e,induced)==want

random_controls()
binary_controls()
subdivision_controls()
print('exact count: 200 mixed random, 384 compressed binary, 128 subdivision tests')
