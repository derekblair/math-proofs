"""Assemble manifests only when all 56 cases have actually verified."""
from pathlib import Path
import hashlib

root=Path('.')
def lines(f):return [s.split() for s in Path(f).read_text().splitlines() if s]
P8=[]
P6=[]
for i in (0,1):
    for k,j,t in lines(f'cases-{i}-8.txt'):
        assert int(j)==i
        P8.append(f'size-{i}-8-{t}' if k=='size' else f'sig-{i}-{t.replace(",","-")}')
    for j,s,d,n in lines(f'cases-{i}-6.txt'):
        assert int(j)==i and int(n)>0
        P6.append(f'p6-{i}-{s.replace(",","-")}-d{d.replace(",","-")}')
C=['contact-1-71','contact-1-77']
assert len(set(P8))==28 and len(set(P6))==26 and len(set(P8+P6+C))==56
assert Path('independent-count.txt').read_text().splitlines()==[
    '0 6 67076 297 341','0 8 35923 3185 5512',
    '1 6 27006 91 107','1 8 15012 1295 1785']
def proof(n):
    p=Path('proof')/n
    assert p.with_suffix('.rc').read_text().strip()=='20'
    status=p.with_suffix('.verify').read_text()
    assert status.startswith('verified RUP additions ')
    doc=p.with_suffix('.fresh.sha256').read_text()
    s=doc.splitlines()
    assert len(s)==2 and s[0].split()[1]==f'proof/{n}.cnf' and s[1].split()[1]==f'proof/{n}.lrat'
    assert all(len(r.split()[0])==64 for r in s)
    return doc,status
for n in P8+P6+C:proof(n)
oldp6hash='952ed7ce2d5ce81cb0425e536a0765006c2b7c4e605caaf375faf537348b4863'
for label,ns in [('p8',P8),('p6',P6),('contact',C)]:
    ns=sorted(ns,key=lambda n:(not n.startswith('size'),n))
    m=''.join(proof(n)[0] for n in ns)
    filename=f'FRESH-{label.upper()}-SHA256SUMS'
    Path(filename).write_text(m)
    digest=hashlib.sha256(m.encode()).hexdigest()
    print(label,len(ns),len(m.splitlines()),digest,
          ('historical manifest MATCH' if digest==oldp6hash else 'historical manifest differs') if label=='p6' else '')
Path('VERIFIED.txt').write_text(''.join(n+' '+proof(n)[1] for n in P8+P6+C))
