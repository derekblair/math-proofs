from itertools import combinations

def es(A):
    return [(i,j) for i,M in enumerate(A) for j in range(i+1,len(A)) if M>>j&1]

def paley():
    Q={x*x%17 for x in range(1,17)}
    return tuple(sum(1<<j for j in range(17) if (j-i)%17 in Q) for i in range(17))

def flag():
    L=[{i,(i+1)%7,(i+3)%7} for i in range(7)]
    F=[(p,i) for i in range(7) for p in sorted(L[i])]
    return tuple(sum(1<<i for i,(q,m) in enumerate(F) if p not in L[m] and q not in L[l])
                 for p,l in F)

PAL_RED={(u,v) for u,v in es(paley()) if (v-u)%17 in (1,4,13,16)}
FLAG_RED={
 (1,20),(2,14),(2,16),(2,17),(3,20),(4,11),(4,16),(4,17),
 (5,8),(5,16),(5,17),(5,20),(6,10),(6,11),(6,13),(6,17),
 (7,12),(7,13),(7,18),(8,10),(8,11),(8,18),(9,12),(9,14),
 (9,16),(9,18),(10,16),(10,19),(11,12),(11,14),(12,15),
 (13,19),(13,20),(14,19),(15,18),(15,19)
}

def tri(A):
    E=set(es(A))
    return [((i,j),(i,k),(j,k)) for i,j,k in combinations(range(len(A)),3)
            if (i,j) in E and (i,k) in E and (j,k) in E]

def sanity(A,R):
    n=len(A);T=tri(A);E=set(es(A))
    assert R<E and len(T)==len(E)==4*n
    assert all(M.bit_count()==8 for M in A)
    assert all(sum(e in q for q in T)==3 for e in E)
    assert all(not (A[i]&A[j]&A[k]) for (i,j),(_,k),_ in T)
    assert all(0 < sum(e in R for e in t) < 3 for t in T)
