"""Search all two-bit modifications of the five published witnesses."""
from collections import Counter
from itertools import combinations
from pathlib import Path

WALSH = [[1-2*((x&a).bit_count()&1) for a in range(512)] for x in range(512)]
for i,h in enumerate((Path(__file__).resolve().parent.parent/'five-seed/seeds.txt').read_text().split()):
    s = [1-2*int(b) for d in h for b in f'{int(d,16):04b}']
    w = [sum(s[x]*WALSH[x][a] for x in range(512)) for a in range(512)]
    p = [a for a in range(512) if abs(w[a]) == 28]
    # Sign-normalized contribution from a flipped position. A pair must
    # never contribute -2 at a peak. The next tier has abs=20, so cannot fail.
    masks = [sum((s[x]*WALSH[x][a]*w[a] < 0) << j for j,a in enumerate(p)) for x in range(512)]
    good = 0
    witnesses = []
    for x,y in combinations(range(512),2):
        if masks[x]&masks[y]: continue
        new = [w[a]-2*(s[x]*WALSH[x][a]+s[y]*WALSH[y][a]) for a in range(512)]
        assert max(map(abs,new))==28
        good+=1
        if 0 in new:witnesses.append((x,y,new.index(0)))
    print(i,len(p),512*511//2,good,len(witnesses),witnesses[:3])
