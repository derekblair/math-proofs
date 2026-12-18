#!/usr/bin/env python3
"""Sparse 3-CNF to exact binary rewards; finite exact verification of digit packing."""
from itertools import product
from random import Random
from collections import Counter
from math import factorial, prod
from pathlib import Path
import importlib.util

q = Path(__file__).with_name("exact-weight-hardness.py")
spec = importlib.util.spec_from_file_location("hardness_stars", q)
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)


def block(seq, groups):
    return [seq[i::groups] for i in range(groups)]


def encode(n, clauses, groups):
    place = [6**j for j in range(len(clauses))]
    rows = []
    for vs in block(list(range(n)), groups):
        row = []
        for a in product((False, True), repeat=len(vs)):
            chosen = dict(zip(vs, a))
            row.append(sum(p for p,c in zip(place,clauses)
                           for v,b in c if v in chosen and chosen[v] == b))
        rows.append(row)
    for ps in block(place,groups):
        rows.append([sum(p*d for p,d in zip(ps,ds))
                     for ds in product(range(3), repeat=len(ps))])
    return rows, 3*sum(place)


def target_choices(rows, target):
    seen = Counter({0:1})
    for row in rows:
        next_seen = Counter()
        for t,m in seen.items():
            for x in row:
                if t+x <= target:
                    next_seen[t+x] += m
        seen = next_seen
    return seen[target]


def run():
    rng = Random(9842)
    fixtures = literal = 0
    for n in range(1,8):
        for trial in range(20):
            cls = [tuple((rng.randrange(n), bool(rng.randrange(2))) for _ in range(rng.randrange(1,4)))
                   for _ in range(1+(trial%5))]
            expect = sum(all(any(a[v] == b for v,b in c) for c in cls)
                         for a in product((False,True),repeat=n))
            for k in range(1,4):
                rows,target = encode(n,cls,k)
                answer = target_choices(rows,target)
                assert answer == expect
                sz = list(map(len,rows))
                if sum(sz)+len(rows) <= 11:
                    coefficient = factorial(sum(sz))//prod(sz)
                    assert base.target_count(rows,target) == coefficient*expect
                    literal += 1
                fixtures += 1
    print(f"{fixtures} exact grouped 3-CNF encodings; {literal} independent literal star counts")


if __name__ == "__main__":
    run()
