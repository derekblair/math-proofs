"""Optional alternate analytic classification of the pinned stable17 e=0 prior misses."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json,sys

def budget(r):
    return min((2*a*a+r*(r-1)+2*(r+a)-1)//(2*(r+a)) for a in range(r))

p=Path(sys.argv[1]); expected=Path(__file__).with_name('GROUP-INPUT.sha256').read_text().strip()
assert sha256(p.read_bytes()).hexdigest()==expected
counts=Counter(); profiles=Counter(); other=0; nword=0;nprofile=0
for x in map(json.loads,p.open()):
    r=1+len(x['p']);active=[u for u in x['p'] if u[3]]
    nword+=x['weight'];nprofile+=1
    assert sum(u[0] for u in x['p'])==15
    if not active:
        k='sink-child'
        extra=0
    elif len(active)==1 and all(not z[3] for z in active[0][3]) and len(active[0][3])<=budget(r):
        k='positive-fan'
        extra=len(active[0][3])
    else:
        other+=x['weight'];continue
    # A=16-r-extra bounds all remaining inward component orders.
    # Internally verified capacity 2b-2 (1 at b=1) applies to those b≤15.
    A=16-r-extra
    assert 0<=A<=15 and 16>=r+max(0,A-2)
    profiles[k]+=1;counts[k]+=x['weight']
assert (nprofile,nword)==(49253,13909481)
assert counts=={'sink-child':3106525,'positive-fan':2694703}
assert profiles=={'sink-child':157,'positive-fan':941}
print('pinned e0 profile projection:',sorted(counts.items()), 'groups',sorted(profiles.items()), 'total',sum(counts.values()))
print('already closed cases only; not an increment')
