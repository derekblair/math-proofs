"""Replay the partition and integer comparison in RamseyEndpoint100.

For each admissible choice on the upper side maximize the blank
and internal edge terms and minimize the contacts. On the lower
side take the minimum allowed F. This does not prove either graph
test or any of the exclusions on the other profiles.
"""
from ast import literal_eval
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint95 import FAMILY


def counts(text, name):
    raw = re.search(rf'def {name} : List Counts :=\s*(\[[^\]]+\])', text)[1]
    data = literal_eval(raw)
    assert len(data) == len(set(data))
    return set(data)


def compare(t, p):
    c = 2*t+p-28
    assert (t == 2 and p == 24) or (t == 3 and p in (22, 23, 24))
    gain = 29 if t == 2 else 43-p
    values = []
    for a in range(5-t):
        for r in range(5-t-a):
            contacts = 2 if t == 2 and r == 2 else 3 if t == 3 and a+r == 1 else 0
            blank_edges = 2*t-2
            for b in range(c+r, 3):
                for h in range(12):
                    for k in range(b, 23-2*h-4*b):
                        if k+10 > 2*h+2*b:
                            continue
                        inside = (2*h, 2*(h+k-r), 2*(h+k+1))[c]
                        upper = inside+blank_edges-2*contacts
                        lower = 2*(gain-(8 if t == 2 else 50-2*p)-4*a-7*r)
                        assert lower > upper
                        values.append(lower-upper)
    print('profile', (t, p, 40), 'bounds', len(values), 'least doubled gap', min(values))
    assert min(values) >= 2


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    old = counts((FAMILY/'RamseyEndpointLists.lean').read_text(), 'at131')
    prior = {z for z in old if z[0] < 6 and z[2] >= 40 and z[2]+2*z[0]+z[1] <= 70}
    source = (FAMILY/'RamseyEndpoint100.lean').read_text()
    four, rest, keep = (counts(source, name) for name in ('forty', 'other', 'remaining'))
    assert (len(four), len(rest), len(keep)) == (4, 4, 11)
    assert len(prior) == 19 and prior == four | rest | keep
    assert rest == {(4, p, 40) for p in range(20, 23)} | {(3, 23, 41)}
    for t, p, s in sorted(four):
        assert s == 40
        compare(t, p)
    print('remaining', sorted(keep))
