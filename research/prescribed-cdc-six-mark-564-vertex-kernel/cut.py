import sys
all_rows = sys.argv[1:] == ["--rows"]
from itertools import combinations
pairs = list(combinations(range(6), 2))
caps = [sum(1 << k for k,(a,b) in enumerate(pairs) if bool(s >> a & 1) != bool(s >> b & 1))
        for s in range(1,32)]
degrees = [sum(1 << k for k,e in enumerate(pairs) if a in e) for a in range(6)]
splitters = [[s-1 for s in range(1,32) if bool(s >> a & 1) != bool(s >> b & 1)]
             for a,b in pairs]
mx = [[0,0,0] for _ in range(11)]
for g in range(1 << 15):
    m = g.bit_count()
    if not 2 <= m <= 10:
        continue
    c = [(g & h).bit_count() for h in caps]
    room = [0]*6
    for (a,b),sp in zip(pairs,splitters):
        l = min(c[k] for k in sp)
        da,db=(g&degrees[a]).bit_count(),(g&degrees[b]).bit_count()
        room[a] += max(3-l,0) if l else (3 if db==0 else 2)
        room[b] += max(3-l,0) if l else (3 if da==0 else 2)
    B = min(70, sum(max(4-(g&d).bit_count(),v) for d,v in zip(degrees,room)))
    s = 2*m-3
    n = 2*(2*m-2 + 9*s + 6*(B//4) + 2*B)+2
    if all_rows: print(g,m,B,n)
    row = mx[m]
    row[0] += 1
    if n > row[1]:
        row[1:] = [n,B]
for m in range(2,11):
    count,n,B = mx[m]
    print(m,count,B,n)
