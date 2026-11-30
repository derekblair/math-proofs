#!/usr/bin/env python3
"""Up to two witnesses for each high/low parity slice of a rooted marked tree."""
import json
import sys


def take_two(values):
    seen = []
    for val in values:
        if val not in seen:
            seen.append(val)
            if len(seen) == 2:
                break
    return tuple(seen)


def paired(a, b, c):
    """XOR sum of exact slices, indexed by desired output bit c."""
    return take_two(x^y for s in (0,1) for x in a[s] for y in b[s^c])


def summarize(tree, marked_bit):
    """Result (P, V), each indexed by constrained bit 0 or 1.

    Each set summary has size 0, 1, or 2. Size 2 certifies multiple values
    without listing all of them. Size 1 is the entire slice if singleton.
    """
    if isinstance(tree, int):
        leaf_lo = 1 << tree
        low_bit = int(tree==marked_bit)
        lows = ((), (leaf_lo,)) if low_bit else ((leaf_lo,), ())
        return ((0,), ()), lows
    a,b = tree
    pa, va = summarize(a, marked_bit)
    pb, vb = summarize(b, marked_bit)
    return (
        tuple(paired(va, vb, c) for c in (0,1)),
        tuple(take_two(paired(pa,vb,c)+paired(va,pb,c)) for c in (0,1))
    )


if __name__=='__main__':
    # Example: echo '[2,[0,1]]' | python3 summary.py 0
    x = int(sys.argv[1])
    P,V = summarize(json.load(sys.stdin),x)
    print(json.dumps({'high':P, 'low':V}))
