#!/usr/bin/env python3
"""Build a full-rank unsigned cover by one-site augmentations of a smaller unsigned cover."""
import sys

def output(E):
    print(1, 0, E[0], E[1], 1, 1, 0, *(v for a in E[2:] for v in (a,1)), 0)

def extend(d, rows):
    fixed = {0,1,2,4,8,16,32,64}
    seen = set()
    parents = set()
    for row in rows:
        nums = tuple(map(int, row.split()))
        E=tuple(sorted(nums[:d]))
        assert len(nums)==2*d and len(set(E))==d and not fixed.intersection(E)
        if E in parents:continue
        parents.add(E)
        for x in range(128):
            if x in fixed or x in E:continue
            child=tuple(sorted((*E,x)))
            if child not in seen:
                seen.add(child);output(child)
    print(f'parent rows={len(parents)} augmented unsigned rows={len(seen)}',file=sys.stderr)

if __name__=='__main__':
    extend(int(sys.argv[1]),sys.stdin)
