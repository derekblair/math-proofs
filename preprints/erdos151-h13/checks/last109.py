"""Revisit the four large profiles with the 27/85 bound."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut83 import inputs
from last108 import eligible, representatives, MARKS
from seven_extensions import possible


def reverse():
    tight, = inputs(22,60).values()
    assert not possible(tight,4,85-60-4,enlarge=False)
    for d,c in enumerate((61,53,47,40),4):
        assert c+7*d-85 == 4-int(d==5)
    for d in range(8):
        for t in range(d+1):
            w = 7-d
            assert (d-t)*w+(d==5)+(t==2)*w <= 5*w+(t==0)
    assert 5*(27*7-170)-4*23 == 3
    print('22/60 budget 21 excluded, degree and mark-count pairs',36)


def test(g,ds,v,t,s):
    n = eligible(g,ds,v,t,s,3)
    if n < 0:
        return 'old'
    spare = 44-s-t
    if spare and not v:
        # All six private groups are full. A degree-seven blank cannot
        # meet the six groups and two lows, all of which are doubles.
        assert t == spare == 1 and min(g) == 4
        return 'blank'
    length = {a:k+sum(bool(a&m) for m in ds) for a,k in zip(MARKS,g)}
    short = [a for a in MARKS if length[a] == 6]
    assert len(short) == n
    links = [(a,b) for a,b in combinations(short,2) if ds.count(a+b)==1]
    low = (*ds,v) if spare else ds
    high = (*MARKS,0) if t else MARKS
    assert len(low) == 10
    # Compute minimal row costs directly from edge floors and order.
    def fits(x,y,improved):
        expense = {a:int(bool(x&a))+int(bool(y&a)) for a in short}
        for a in short:
            total = 0
            for b in MARKS:
                if b == a:
                    continue
                z = ds.count(a+b)
                order = 32-length[b]+z
                floor = {24:59,25:68,26:77,27:85,28:93}[order]
                if improved and order==27 and length[b]==6 and t==1:
                    # A single shared double. The other four marks each
                    # have four private and three double neighbors.
                    u = a+b
                    outside = [m for m in low if not u&m]
                    remaining = [m for m in ds if not u&m]
                    assert z == 1 and len(remaining) == 6
                    assert all(k == 4 and sum(bool(c&m) for m in remaining)==3
                               for c,k in zip(MARKS,g) if not c&u)
                    # Sum loads on U. Subtract twice the possible internal
                    # low edges, then contacts with the spare outside.
                    rows = [sum(bool(c&m) for m in low) for c in (a,b)]
                    internal = (rows[0]-1)*(rows[1]-1)
                    extra = bool(x&u)+bool(y&u)
                    assert len(outside)==6+int(spare and not v&u)
                    charge = 4*(len(outside)-6)
                    loss = 22+extra-2*internal-charge-2*6
                    if loss > 3+t:
                        floor = 86
                total += floor-131-s+9*(38-order)-int(bool(v&(a+b)))+z
            if total > 16+s+expense[a]:
                return False
        return True

    ways = [(x,y) for pool in (low,high) for x,y in combinations_with_replacement(pool,2)
            if fits(x,y,False)]
    if not ways:
        return '85'
    if not any(fits(x,y,True) for x,y in ways):
        return 'loss'
    return 'linked' if links else 'unlinked' if n else 'none'


def main():
    reverse()
    total = Counter()
    for t,p,s in [(0,24,44),(1,23,43),(1,24,42),(2,22,42)]:
        counts = Counter()
        for g in combinations_with_replacement(range(5),6):
            if sum(g) == p:
                for ds,v in representatives(g,34-t-p,44-s-t):
                    counts[test(g,ds,v,t,s)] += 1
        total.update(counts)
        print('t p s, at 108, fail blank 85 loss, survive no-six unlinked linked')
        print(t,p,s,sum(counts.values())-counts['old'],
              *(counts[k] for k in ('blank','85','loss','none','unlinked','linked')))
    assert sum(total.values()) == 189 and total['old'] == 138
    assert total == dict(old=138,blank=3,**{'85':3},loss=3,none=16,unlinked=25,linked=1)
    print('left',total['none']+total['unlinked']+total['linked'])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB last109.py')
    main()
