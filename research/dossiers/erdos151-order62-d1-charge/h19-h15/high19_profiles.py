"""Enumerate rooted signatures of the dense marked ambient C9 atlas."""
from functools import cache
from itertools import permutations
from pathlib import Path
import json
A=json.loads(Path(__file__).with_name('positive-c9-charts.json').read_bytes())
assert len(A)==14
@cache
def signatures(d):
    ans=set()
    for R in A:
      assert sum(x.bit_count() for x in R) in (28,30)
      for w in range(9):
       N=tuple(v for v in range(9) if R[w]>>v&1)
       if len(N)!=d:continue
       Y=set(range(9))-set(N)-{w}
       for order in permutations(N):
        seq=tuple(sorted(sum(1<<j for j,n in enumerate(order) if R[x]>>n&1) for x in Y))
        ans.add(seq)
    return tuple(sorted(ans))

