#!/usr/bin/env python3
"""A covering signed hull bank by affine-basis-preserving extension."""
import sys
from itertools import product

def extend(rows, r):
    seen = set()
    fixed = {0, *(1 << i for i in range(r))}
    for row in rows:
        nums = tuple(map(int, row.split()))
        if not nums: continue
        n = len(nums) // 2
        assert 2*n == len(nums)
        extra = dict(zip(nums[:n], nums[n:]))
        assert len(extra) == n and not extra.keys() & fixed
        assert set(extra.values()) <= {-1, 1}
        for x, sign in product(range(1 << r), (-1, 1)):
            if x in fixed or x in extra: continue
            code = tuple(sorted((*extra.items(), (x, sign))))
            if code not in seen:
                seen.add(code)
                print(*(a for a,b in code), *(b for a,b in code))
    print(f"augmented signed coordinate rows={len(seen)}", file=sys.stderr)

if __name__ == '__main__':
    extend(sys.stdin, int(sys.argv[1]))
