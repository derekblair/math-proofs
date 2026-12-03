"""Independently count signed voltage orbits by Burnside's lemma over F_3."""
from make_input import R, cover, action_matrices, lifted_permutations

def negative(A):
    return tuple(tuple(-x%3 for x in row)for row in A)

def multiply(A,B):
    columns=list(zip(*B))
    return tuple(tuple(sum(x*y for x,y in zip(row,col))%3 for col in columns)
                 for row in A)

def rank(M):
    A=[list(row)for row in M]
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A))if A[i][j]),None)
        if i is None:
            continue
        A[k],A[i]=A[i],A[k]
        h=A[k][j]
        A[k]=[h*x%3 for x in A[k]]
        for i in range(k+1,len(A)):
            b=A[i][j]
            A[i]=[(x-b*y)%3 for x,y in zip(A[i],A[k])]
        k+=1
    return k

I=tuple(tuple(int(a==b)for a in range(16))for b in range(16))
for i in (1,11,12):
    X=cover(R[i])
    G=action_matrices(X,lifted_permutations(R[i]))
    G |= {negative(p) for p in G}
    assert I in G
    assert all(multiply(A,B) in G for A in G for B in G)
    fixed=[]
    for A in G:
        E=tuple(tuple((x-y)%3 for x,y in zip(a,b))for a,b in zip(A,I))
        fixed.append(3**(16-rank(E)))
    s=sum(fixed)
    assert s%len(G)==0
    print(i,len(G),s//len(G)-1)
