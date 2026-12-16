from pathlib import Path
import json
from math import prod
D=json.loads(Path('quartic-witnesses.json').read_text())
roots=D['roots']
certs={int(p):c for p,c in D['pratt'].items()}
proved={2}
def verify_prime(p):
    if p in proved:return
    a,fac=certs[p]
    assert 1<a<p and fac==sorted(fac) and len({q for q,e in fac})==len(fac)
    assert all(2<=q<p and e>=1 for q,e in fac)
    for q,e in fac:verify_prime(q)
    assert prod(q**e for q,e in fac)==p-1
    assert pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fac)
    proved.add(p)
for a,p in roots:
    verify_prime(p)
    assert p>2 and (a*a+1)%p==0 and (a*a+1)%(p*p)!=0
trace=Path('quartic60.log').read_text().splitlines()
seen=[int(l.split()[1]) for l in trace if l.startswith('SURVIVOR ')]
assert sorted(seen)==[a for a,p in roots] and len(set(seen))==46 and len(trace)==47
assert trace[-1]=='QUARTIC_ROOTS 2 1000000000000000 generated=86497493 second_ok=46 third_root_hits=0 third_batch_hits=0'
assert 'count-with-powers-of-2=86497493' in Path('quartic60-count.log').read_text()
print(f'Exact Pratt primality and exponent-one witnesses for all {len(roots)} survivors; {len(proved)} distinct certified primes.')
