#!/usr/bin/env python3
"""Generate the complete legal pool after independently validating unary cycles."""
import itertools,sys
from verify_global import validate,read,overlap,N,S,EXPECTED
assert len(sys.argv)==2
U=list(validate(read(sys.argv[1])))
assert all(len(c)==1 for c in U)
excluded={x[0]for x in U}
assert len(excluded)==len(U)==EXPECTED[0]
for a,b in itertools.combinations(range(4,N),2):
    for g in range(S):
        if (a,b,g) not in excluded|overlap:print(a,b,g)
