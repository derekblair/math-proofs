"""Test the 42-incidence restriction without estimating deleted low edges.

Use the originals of the 189 inventories, without the §961 or §968
filters. Assume article floors 59,68,77,85,93 through a six, with 86
at 27 when the four private groups are full and there is one blank.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from last108 import representatives, MARKS


def tight():
    costs = Counter()
    for d in range(8):
        for r in range(d+1):
            if not r and d != 4:
                continue
            price = 2*((d-r)*(7-d)+(d==5))+3*(r==0)
            budget = 9*(7-d)+(r==1)
            assert price <= budget
            if price == budget:
                costs[r,d] += 1
    assert [d for r,d in costs if r==1] == [6]
    assert 2*23*4+3 == 9*(27*7-170)+16 == 187
    assert (7-4)+2*(7-6) > 4
    print('tight (marks, degree) at blank degree four',sorted(costs))


def all_rows(g, ds, t, s):
    lengths = {a:k+sum(bool(m&a) for m in ds) for a,k in zip(MARKS,g)}
    six = {a for a in MARKS if lengths[a]==6}
    cases = Counter()
    for a in six:
        partners = set()
        charged = set()
        for b in MARKS:
            if b == a:
                continue
            z = ds.count(a+b)
            n = 32-lengths[b]+z
            f = {24:3,25:3,26:3,27:2,28:1}[n]
            if s == 42 and t == 1 and n >= 27:
                left = [m for m in ds if not m & (a+b)]
                marks = [c for c in MARKS if c not in (a,b)]
                assert n == 27 and z == 1 and b in six and min(g)==4
                assert sorted(left) == sorted(i+j for i,j in combinations(marks,2))
                f = 3
            if z:
                partners.add(b)
                if t == 1 or b not in six:
                    charged.add(b)
            assert f+z >= 3+int(b in charged)
            cases[n] += 1
        assert len(partners)>=2
        if t == 1:
            assert len(charged)>=2 and t+len(charged)>2
        elif not charged:
            assert t == 2 and len(six)>=3 and len(six)*t>4
    return six,cases


def main():
    tight()
    cases = Counter()
    for t,p,s in [(0,24,44),(1,23,43),(1,24,42),(2,22,42)]:
        counts = Counter()
        for g in combinations_with_replacement(range(5),6):
            if sum(g)!=p:
                continue
            for ds,v in representatives(g,34-t-p,44-s-t):
                counts['all'] += 1
                if s == 42:
                    six,cuts = all_rows(g,ds,t,s)
                    cases.update(cuts)
                    if t == 1 and not v:
                        assert min(g)==4 and len(ds)==9 and 6+2>7
                        counts['blank'] += 1
                        continue
                    if any(a!=v for a in six):
                        counts['free'] += 1
                        continue
                    assert len(six)+t<=2
                else:
                    six = {a for a,k in zip(MARKS,g) if k+sum(bool(a&m) for m in ds)==6}
                linked = any(a+b in ds for a,b in combinations(six,2))
                counts['linked' if linked else 'unlinked' if six else 'none'] += 1
        print('t p s all, spare blank, uncharged six, survive no-six unlinked linked')
        data = tuple(counts[k] for k in ('all','blank','free','none','unlinked','linked'))
        assert data == {(0,24,44):(7,0,0,3,4,0), (1,23,43):(23,0,0,4,18,1),
                        (1,24,42):(48,11,32,2,3,0), (2,22,42):(111,0,104,7,0,0)}[t,p,s]
        print(t,p,s,*data)
    assert cases == {24:148,25:674,26:378,27:48,28:2}
    print('ordered pairs through sixes at 42 by order', sorted(cases.items()))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('usage: python3 -IB last110.py')
    main()
