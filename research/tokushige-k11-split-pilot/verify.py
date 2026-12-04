from itertools import product
from collections import Counter
from pathlib import Path
from math import factorial
from functools import lru_cache
import re

def multinomial(h):
    f=factorial(sum(h))
    for n in h:f//=factorial(n)
    return f
def hist(n,phase):
    return tuple(n//3+((d-phase)%3<n%3) for d in range(3))

@lru_cache
def local(parts,phase):
    types=tuple(t for (t,n) in parts for _ in range(n))
    h=hist(len(types),phase)
    if len(parts)==1:
        t=parts[0][0]
        vec=tuple(h[(d+(t//3 if i==1 else t%3 if i==2 else 0))%3] for i in range(3) for d in range(3))
        return multinomial(h), [(vec,1)]
    assert len(types)<=6
    dist=Counter()
    for d in product(range(3),repeat=len(types)):
        if tuple(d.count(i) for i in range(3))!=h:continue
        v=tuple(sum((x-(t//3 if i==1 else t%3 if i==2 else 0))%3==j
              for t,x in zip(types,d)) for i in range(3) for j in range(3))
        dist[v]+=1
    assert sum(dist.values())==multinomial(h)
    return multinomial(h), tuple(dist.items())

def check(p,blocks,count,den,need):
    gen=Counter()
    G=[];mass=1;dprod=1;shape=[]
    for parts,phase in blocks:
        for t,n in parts:gen[t]+=n
        n=sum(n for _,n in parts); shape.append(n)
        m,law=local(parts,phase);mass*=m
        if len(parts)>1:dprod*=m
        G.append(law)
    assert tuple(gen[i] for i in range(9))==p and sum(p)==34
    actual=0
    for rows in product(*G):
        counts=[sum(v[i] for v,_ in rows) for i in range(9)]
        if not all(11-i//3<=q<=12+i//3 for i,q in enumerate(counts)):continue
        c=1
        for _,v in rows:c*=v
        actual+=c
    shape=tuple(sorted(shape))
    inp_mass,bad=tail[shape]
    assert dprod==den and actual==count and mass==inp_mass and mass%den==0
    assert need==bad//(mass//den)+1 and actual*(mass//den)>bad
    seen.add(shape)

tail={}
for r in Path('TAIL-ROSTER.tsv').read_text().splitlines():
    ok,mass,bad,size,*shape=map(int,r.split())
    if not ok:continue
    assert size==len(shape) and tuple(shape) not in tail and mass>bad
    tail[tuple(shape)]=(mass,bad)

seen=set(); passed=set(); failed={}; labelmap={}
phase=r'\[([0-8]+):([0-2])\]'
oldpat=re.compile(r'(\d+) (\d+) 1 count \d+ prefix (\d+)/(\d+) threshold (\d+)/(\d+) p ([0-9 ]+) blocks (.+)')
splitpat=re.compile(r'(\d+) (\d+) covered prefix (\d+)/(\d+) threshold (\d+)/(\d+) profile ([0-9 ]+) blocks (.+)')
for m in sorted(Path().glob('AUGMENTED-?.log')):
    for row in m.read_text().splitlines():
        if row.startswith('passed'):continue
        f=row.split();key=tuple(map(int,f[:2]));assert key not in labelmap
        if f[2]=='0':
            p=tuple(map(int,row.split(' p ')[1].split()))
            failed[key]=p;labelmap[key]=p;continue
        hit=oldpat.fullmatch(row);assert hit,row
        count,den,need,den2=map(int,hit.groups()[2:6]);assert den2==den
        p=tuple(map(int,hit[7].split()));labelmap[key]=p
        chk=[(tuple((int(t),p[int(t)]) for t in tag),int(f)) for tag,f in re.findall(phase,hit[8])]
        check(p,chk,count,den,need);passed.add(key)
before=len(passed)
for m in sorted(Path().glob('SPLIT-?.log')):
    for row in m.read_text().splitlines():
        hit=splitpat.fullmatch(row);assert hit,row
        k=tuple(map(int,hit.groups()[:2])); assert k in failed and k not in passed
        p=tuple(map(int,hit[7].split())); assert p==failed[k]
        count,den,need,den2=map(int,hit.groups()[2:6]);assert den2==den
        blocks=[]
        for tag,ph in re.findall(r'\[((?:[0-8]:\d+,)+)([0-2])\]',hit[8]):
            atoms=tuple(tuple(map(int,a.split(':'))) for a in tag.rstrip(',').split(','))
            blocks.append((atoms,int(ph)))
        check(p,blocks,count,den,need)
        passed.add(k)
assert len(labelmap)==564 and before==547 and len(passed)==564
Path('USED-TAILS.tsv').write_text(''.join(','.join(map(str,s))+f'\t{tail[s][0]}\t{tail[s][1]}\n' for s in sorted(seen)))
print(f'Exact checked all {len(passed)} pinned normalized prefix labels: {before} unsplit, {len(passed)-before} split. {len(seen)} used tail shapes.')
