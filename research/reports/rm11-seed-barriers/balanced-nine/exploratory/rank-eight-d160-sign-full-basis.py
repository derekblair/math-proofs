#!/usr/bin/env python3
"""Put all basis-normalized signs on a covering unsigned hull bank."""
import sys
n=int(sys.argv[1]);d=n-8
for l in sys.stdin:
    z=tuple(map(int,l.split())); assert len(z)==2*d and all(x==1 for x in z[d:])
    for s in range(1<<d):
        print(*z[:d],*(1-2*(s>>j&1) for j in range(d)))
