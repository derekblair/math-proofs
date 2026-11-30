"""Reconcile independent census, exact shard logs, and order-39 witness."""
import re
from collections import Counter
from pathlib import Path

cuts = [0,4000,11000,12000,16000,36000,60000,108000,212473]
hist = Counter()
count = calls = 0

def numbers(s):
    return {int(k):int(v) for k,v in re.findall(r'(\d+):(\d+)',s)}

for lo,hi in zip(cuts,cuts[1:]):
    status = Path(f'status11-{lo}.txt').read_text().splitlines()
    assert len(status)==2 and status[0].startswith('started ') and status[1].startswith('exit 0 at ')
    g = Path(f'generate11-{lo}.txt').read_text().split()
    e = Path(f'exact11-{lo}.txt').read_text().split()
    assert ' '.join(g[:7]) == f'k 11 reps 212473 range {lo} {hi}'
    assert tuple(g[7:12:2]) == ('calls','rows','byOpp')
    n = int(g[10]); calls += int(g[8])
    assert e[:6] == ['rows',str(n),'balanced-anchor',str(n),'unresolved','0']
    assert e[-5:] == ['dyadic',str(n),'exact','fallback','0']
    assert Path(f'unresolved11-{lo}.txt').stat().st_size == 0
    h = numbers(' '.join(g[12:]))
    assert sum(h.values())==n and numbers(' '.join(e))=={k+16:v for k,v in h.items()}
    hist.update(h); count += n
    print(f'{lo:>6} {hi:>6}: {n:>10} rows; every row exact-certifies and zero fallback.')
census = Path('bins11-summary.txt').read_text().split()
assert census[:7] == ['k','11','reps','212473','range','0','18446744073709551615']
assert hist == numbers(' '.join(census[12:]))
assert count==int(census[10])==1409063901 and calls==int(census[8])
assert min(hist)==11 and max(hist)==23
print(f'{count} rows; maximum order {max(hist)+16}; all aggregates match the unsubdivided census.')
