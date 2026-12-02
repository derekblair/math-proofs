from itertools import combinations,product
from math import gcd
def repeat(P,k):
    r={0}
    for _ in range(k):r={a+b for a,b in product(r,P)}
    return r
cases=0
for M in range(1,11):
    for sz in range(M):
        for middle in combinations(range(1,M),sz):
            P=(0,*middle,M)
            if gcd(*P)!=1:continue
            C=M*(M-1)
            for k in (max(1,2*(M-1)),max(1,2*(M-1))+1,max(1,2*(M-1))+3):
                assert set(range(C,k*M-C+1))<=repeat(P,k)
                cases+=1
for L in range(4,8193):
    target=1<<(L-1).bit_length()
    assert L<=target<=2*L-1

# An arithmetical limitation of the joint-offset tests, not graph realizations.
single=({4,6,7},{3,6,7},{3,5,6,8})
double=({6,9},{8},{6,8,9})
for i,(X,Y,J,t) in enumerate((
    ({13,14,15,16,23,123,191,192},{61,62,63,64},set(range(5)),3),
    ({12,14,15,16,24,189,191,192},{60,62,63,64},set(range(5))|{7},4),
    ({12,14,15,16,22,189,191,192},{60,62,63,64},set(range(6))|{7},4),
)):
    dyads={1<<a for a in range(2,12)}
    assert all(not (({x+s for x in P for s in single[i]})&dyads) for P in (X,Y))
    sets=[{x+t for x in P}&dyads for P in (X,Y)]
    assert sets==[{16},{64}],sets
    A={x+y for x in X for y in Y}
    assert all(not ({z+s for z in A}&dyads) for s in double[i])
    assert all({z+s for z in A}&dyads for s in J)
print(f'PASS: {cases} exact elementary sumset controls, 8189 dyadic interval checks, and 3 explicitly non-graph spectral countermodels')
