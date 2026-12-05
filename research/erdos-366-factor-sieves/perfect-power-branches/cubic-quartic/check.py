from pathlib import Path
def lines(s):
    return Path(s+'.log').read_text().strip().splitlines()
assert lines('direct-fwd')==['DIRECT_TOTAL 99999 22163 other_hits=0']
assert lines('direct-rev')==['DIRECT 2 9','REV 12168','DIRECT_TOTAL 99999 22174 other_hits=1']
assert lines('pure-fwd')==['ROOTS 2 100000 total=821 sum=28106082 wheel=396 root_hits=0 batch_hits=0']
assert lines('pure-rev')==['PURE 2 1','PURE 23 169','ROOTS 2 100000 total=821 sum=28204439 wheel=389 root_hits=2 batch_hits=0']
assert [int(l.split('=')[-1]) for l in lines('independent')]==[9050013,2855849]
assert lines('fwd39')==['ROOTS 2 10000000000000 total=9050013 sum=30200656241816526905 wheel=6321261 root_hits=0 batch_hits=0']
assert lines('rev36')==['PURE 2 1','PURE 23 169','ROOTS 2 1000000000000 total=2855849 sum=953530094138715096 wheel=1968737 root_hits=2 batch_hits=0']
print('Exact optimized and independent control counts agree; no forward pure cube in the stated bound.')
