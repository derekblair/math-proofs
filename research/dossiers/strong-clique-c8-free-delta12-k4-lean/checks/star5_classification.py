import itertools
V=range(5); P=list(itertools.combinations(V,2))
def cycles():
    for L in (3,4,5):
        for S in itertools.permutations(V,L):
            if S[0]!=min(S): continue
            yield [tuple(sorted((S[i],S[(i+1)%L]))) for i in range(L)]
CY=list(cycles())
for m in (4,5,6):
    good=[]
    for F in itertools.combinations(P,m):
        Fs=set(F)
        if not any(len(c)+sum(e in Fs for e in c)==8 for c in CY):
            degs=sorted(sum(v in e for e in F) for v in V)
            good.append(degs)
    print(m, len(good), set(map(tuple,good)))
