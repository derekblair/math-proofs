from itertools import combinations

def feasible(n, bits, absolutes):
    N=[set() for _ in range(n)]
    for j,(u,v) in enumerate(combinations(range(n),2)):
        if bits>>j&1:
            N[u].add(v);N[v].add(u)
    return all(len(N[u]&N[v])<=1 for u,v in combinations(range(n),2)) and all(
        len(N[u]&absolutes)==0 and all(not (N[v]&N[u]) for v in N[u])
        for u in absolutes)

num=0
for r in range(2,6):
    geometry=[]
    for ed in range(1<<(r*(r-1)//2)):
        for a in range(1<<r):
            absolute={i for i in range(r) if a>>i&1}
            if feasible(r,ed,absolute):
                geometry.append(ed.bit_count()-(r-len(absolute)))
                num+=1
    print(r,'maximum geometric local edge score',max(geometry))
    assert max(geometry)==r-2

cases=0
for q in range(2,86,2):
    M=q*(q+1)**2//2
    for r in range(2,min(50,q*q+q+1)):
        n=q*q+q+1-r
        for x in range(-3,10):
            edges=M-r*q+r*(r-1)//2-1+x
            delta=(q+1)*n-2*edges
            c=delta-(r+1)*q
            assert c==3-r*r-2*x
            for sigma in [0,q//2,q,q+1]:
                h=n-delta+sigma
                charge=q*delta-(r+1)*h
                assert charge==(c+r*(r+1))*q+(r+1)*(c+r-1-sigma)
                assert charge-2*sigma==(c+r*r-3)*q+(r+3)*(q-sigma)+(r+1)*(c+r-1)
                cases+=1
print('literal marked local graphs',num,'charge arithmetic cases',cases)
