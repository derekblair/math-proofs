#!/usr/bin/env python3
import json

def read(path):
    result = {}
    for line in open(path):
        obj=json.loads(line)
        if "flags" in obj:
            key=tuple(obj['packet'])
            assert key not in result
            result[key]=(obj['n'],obj['automorphism'],obj['physical'],
                         tuple(sorted(a['ordinal'] for a in obj['flags'])))
    return result
A,B=read("PROJECT3.log"),read("PROJECT6.log")
assert A==B and len(A)==101 and sum(x[0] for x in A.values())==2486
assert sum(len(x[3]) for x in A.values())==10
assert sum(len(x[3])==x[0] for x in A.values())==2
print("PASS: same 101 packet orbits, 2486 chart orbits, ten excluded charts in two whole packet orbits")
