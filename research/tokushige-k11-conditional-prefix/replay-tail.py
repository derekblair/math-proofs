import re, subprocess, sys
from pathlib import Path
h={}
for line in Path('conditional-shapes.tsv').read_text().splitlines():
    good, mass, bad, _, *s = map(int, line.split())
    if good: h[tuple(s)]=(mass,bad)
needed=set()
for f in Path().glob('CONDITIONAL-?.log'):
    for x in f.read_text().splitlines():
        if ' blocks' not in x:continue
        l, groups=x.split(' blocks')
        p=tuple(map(int,l.split(' p ')[1].split()))
        ns=tuple(sorted(sum(p[int(i)] for i in g) for g in re.findall(r'\[([0-8]+):[0-2]\]',groups)))
        needed.add(ns)
needed=sorted(needed,key=lambda s:(len(s),s))
if '--all-tail' not in sys.argv: needed=needed[:3]
for s in needed:
    r=subprocess.run([sys.argv[1],*map(str,s)],capture_output=True,text=True,check=True)
    m,bad=map(int,re.search(r'passes leaves \d+ mass (\d+) combined bound (\d+)',r.stdout).groups())
    assert (m,bad)==h[s], (s,m,bad,h[s])
    print(f"tail envelope {s}: mass {m}, bad {bad}",flush=True)
print(f"{len(needed)} exact tail envelopes replayed",flush=True)
