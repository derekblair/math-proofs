# HC7-3: K7 minus <=3 edges is Hamilton-connected (all labeled M).
import itertools
E=list(itertools.combinations(range(7),2)); bad=0
for k in range(4):
    for M in itertools.combinations(E,k):
        Ms=set(M)
        for a,b in itertools.combinations(range(7),2):
            R=[v for v in range(7) if v not in (a,b)]
            if not any(all((min(s[i],s[i+1]),max(s[i],s[i+1])) not in Ms for i in range(6)) for s in ((a,)+p+(b,) for p in itertools.permutations(R))): bad+=1
print('HC7-3 bad',bad)
