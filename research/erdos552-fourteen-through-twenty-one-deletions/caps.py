from itertools import product,permutations,combinations
def add(A,u,v):
    if u==v or A[u]>>v&1:return False
    if any(A[x]&A[v] for x in range(len(A)) if (A[u]>>x)&1):return False
    A[u]|=1<<v;A[v]|=1<<u
    return True
def examine(groups,out):
    n=3*groups
    E=list(combinations(range(1,groups),2));per=list(permutations(range(3)))
    core=0; extensions=0; paths=0
    for lists in product(per,repeat=len(E)):
        A=[0]*(n+out)
        assert all(add(A,j,3*i+j) for i in range(1,groups) for j in range(3))
        if not all(add(A,3*i+j,3*k+p[j]) for (i,k),p in zip(E,lists) for j in range(3)):continue
        core+=1
        assert all(add(A,i,j) for i,j in combinations(range(n,n+out),2))
        def append(u,G):
            nonlocal extensions,paths
            if u==n+out:extensions+=1;return
            for arr in product(range(3),repeat=groups):
                N=G.copy()
                if all(add(N,u,3*i+j) for i,j in enumerate(arr)):
                    paths+=1;append(u+1,N)
        append(n,A)
    return (core,extensions,paths)
for g,o in [(3,3),(4,2)]:
 print(g,o,examine(g,o))
