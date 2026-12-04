from itertools import permutations, product
from collections import Counter
from pathlib import Path
from math import factorial
import re

def load(prefix):
    records = {}
    for path in sorted(Path().glob(prefix + '-?.log')):
        for row in path.read_text().splitlines():
            parts = row.split()
            if parts and parts[0].isdigit():
                key = tuple(map(int, parts[:2]))
                assert key not in records
                records[key] = (int(parts[2]), row)
    return records

def multi(h):
    answer = factorial(sum(h))
    for x in h:
        answer //= factorial(x)
    return answer

table={}
for line in Path('conditional-shapes.tsv').read_text().splitlines():
    status, mass, bad, ell, *shape = map(int,line.split())
    assert len(shape)==ell and tuple(shape) not in table
    if status:
        table[tuple(shape)]=(mass,bad)

def check(line):
    match=re.fullmatch(r'\d+ \d+ 1 count \d+ prefix (\d+)/(\d+) threshold (\d+)/(\d+) p ([\d ]+) blocks((?: \[[0-8]+:[0-2]\])+)',line)
    assert match, line
    got, den, need, den2 = map(int, match.groups()[:4])
    profile = list(map(int, match[5].split()))
    assert len(profile)==9 and sum(profile)==34 and den==den2
    blocks = [(tuple(map(int,g)),int(f)) for g,f in re.findall(r'\[([0-8]+):([0-2])\]',match[6])]
    assert sorted(t for s,_ in blocks for t in s)==[i for i,w in enumerate(profile) if w]
    fixed=[0]*9
    premass=1
    totalmass=1
    lengths=[]
    laws=[]
    for block, phase in blocks:
        types=[t for t in block for _ in range(profile[t])]
        n=len(types); lengths.append(n)
        floor, r = divmod(n,3)
        h = [floor + int((d-phase)%3<r) for d in range(3)]
        totalmass*=multi(h)
        if len(block)==1:
            lab=block[0]
            for d,w in enumerate(h):
                fixed[d]+=w
                fixed[3+(d-lab//3)%3]+=w
                fixed[6+(d-lab%3)%3]+=w
        else:
            assert n<=6
            out=Counter()
            for digits in product(range(3), repeat=n):
                if [digits.count(d) for d in range(3)]!=h:
                    continue
                tup=tuple(sum((w-(t//3 if i==1 else t%3 if i==2 else 0))%3==d
                    for t,w in zip(types,digits)) for i in range(3) for d in range(3))
                out[tup]+=1
            assert sum(out.values())==multi(h)
            laws.append(tuple(out.items()))
            premass*=multi(h)
    check_got=0
    for blocks in product(*laws):
        a,b=zip(*blocks)
        h=[fixed[d]+sum(x[d] for x in a) for d in range(9)]
        if all(11-d//3<=h[d]<=12+d//3 for d in range(9)):
            product_mass=1
            for v in b:product_mass*=v
            check_got += product_mass
    mass,bad=table[tuple(sorted(lengths))]
    assert mass==totalmass and den==premass and got==check_got
    assert mass%den==0 and need==bad//(mass//den)+1 and got*(mass//den)>bad

cond, base = load('CONDITIONAL'), load('BASELINE')
assert len(cond)==564 and cond.keys()==base.keys()
wins = [cond[k][1] for k in cond if cond[k][0]]
gains = sum(cond[k][0] and not base[k][0] for k in cond)
losses= sum(base[k][0] and not cond[k][0] for k in cond)
for w in wins:check(w)
print(f"{len(cond)} sampled labels; {sum(x[0] for x in base.values())} baseline; {len(wins)} exact conditional; {gains} gained; {losses} lost")
print(f"{len(wins)} literal prefix certificates independently verified")
